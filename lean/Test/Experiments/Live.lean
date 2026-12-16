import experiments.Server
import Savi.Store.Check

/-!
Live HTTP contract tests against an isolated PostgreSQL database. Requests
use independent TCP connections, including races between two API instances.
-/

namespace Test.Experiments.Live

open Lean Std.Async

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def value {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok result => pure result
  | .error error => throw (IO.userError error)

private def object (fields : List (String × Json)) : Json := Json.mkObj fields

private def text (json : Json) (name : String) : IO String :=
  value ((json.getObjVal? name).bind Json.getStr?)

private def count (json : Json) (name : String) : IO Nat :=
  value ((json.getObjVal? name).bind Json.getNat?)

private structure Response where
  status : Nat
  body : Json
  headers : List String

private def Response.values (response : Response) (name : String) : List String :=
  response.headers.filterMap fun line =>
    let pieces := line.splitOn ":"
    if (pieces.headD "").toLower == name then
      some ((String.intercalate ":" (pieces.drop 1)).trimAscii.toString)
    else none

/-- The fixture bounds both its receive wait and the number of response chunks. -/
private def receive (socket : TCP.Socket.Client) : Async ByteArray := do
  let mut bytes := ByteArray.empty
  for _ in [:128] do
    let next ← Selectable.one #[
      .case (socket.recvSelector 16384) fun data => pure (some data),
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat 5000)) fun _ => pure none
    ]
    match next with
    | none => throw (IO.userError "HTTP receive timed out")
    | some none => return bytes
    | some (some chunk) => bytes := bytes ++ chunk
  throw (IO.userError "HTTP response exceeded fixture bound")

private def exchange (address : Std.Net.SocketAddress) (wire : String)
    (halfClose : Bool := false) : Async Response := do
  let socket ← TCP.Socket.Client.mk
  socket.connect address
  socket.send wire.toUTF8
  if halfClose then socket.shutdown
  let some raw := String.fromUTF8? (← receive socket)
    | throw (IO.userError "non-UTF8 HTTP response")
  let parts := raw.splitOn "\r\n\r\n"
  let header := parts.headD ""
  let body := String.intercalate "\r\n\r\n" (parts.drop 1)
  let lines := header.splitOn "\r\n"
  let statusText := (lines.headD "").splitOn " " |>.drop 1 |>.headD ""
  let some status := statusText.toNat?
    | throw (IO.userError "invalid HTTP response status")
  let json := (Json.parse body).toOption.getD (.str body)
  return { status, body := json, headers := lines.drop 1 }

private def request (address : Std.Net.SocketAddress) (method target : String)
    (body : String := "") (key : Option String := some "fixture-api-key")
    (media : String := "application/json") (declaredLength : Option Nat := none) : Async Response := do
  let auth := key.map (fun k => s!"statsig-api-key: {k}\r\n") |>.getD ""
  let length := declaredLength.getD body.toUTF8.size
  let wire := s!"{method} {target} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n{auth}Content-Type: {media}\r\nContent-Length: {length}\r\n\r\n{body}"
  exchange address wire

private def expectRaw (address : Std.Net.SocketAddress) (method target body : String)
    (status : Nat) : Async Json := do
  let result ← request address method target body
  check (result.status == status)
    s!"{method} {target}: expected {status}, got {result.status}: {result.body.compress}"
  let contentTypes := result.values "content-type"
  check (contentTypes.length == 1 && (contentTypes.headD "").startsWith "application/json")
    s!"{method} {target}: expected exactly one JSON Content-Type"
  pure result.body

private def expect (address : Std.Net.SocketAddress) (method target : String) (body : Json)
    (status : Nat) : Async Json := expectRaw address method target body.compress status

private def createBody (name : String) (maximum : Nat := 100) : Json := object [
  ("name", .str name), ("metricName", .str "conversion"),
  ("baseline", object [("label", .str "control")]),
  ("candidate", object [("label", .str "treatment")]),
  ("alpha", .str "1/20"), ("bound", .str "1"), ("margin", .str "0"),
  ("minAdmitted", toJson (1 : Nat)), ("maxAdmitted", toJson maximum)
]

private def decimalSource (weight : String := "1.00") : String :=
  "{\"name\":\"decimal-values\",\"metricName\":\"conversion\",\"baseline\":{},\"candidate\":{\"weight\":" ++
  weight ++ ",\"nested\":[2.50,{\"x\":-0.100,\"zero\":0e-20}]}}"

private def assignmentBody (name unit : String) : Json := object [
  ("configName", .str name), ("user", object [("userID", .str unit)])
]

private def event (name unit score : String) : Json := object [
  ("eventName", .str "conversion"), ("user", object [("userID", .str unit)]),
  ("value", .str score), ("metadata", object [("configName", .str name), ("finalized", .bool true)])
]

private def events (entries : List Json) : Json := object [("events", toJson entries)]

private def resultPath (id : String) : String :=
  s!"/console/v1/experiments/{id}/pulse_metric_result?control=baseline&test=candidate&metricID=conversion"

private def results (address : Std.Net.SocketAddress) (id : String) : Async Json := do
  let response ← expect address "GET" (resultPath id) .null 200
  pure (response.getObjValD "data")

private abbrev Tickets := Std.Mutex (List Nat × Nat)

private def draw (tickets : Tickets) : Async Savi.Ticket :=
  tickets.atomically do
    let (script, serial) ← get
    let (n, rest) := match script with
      | [] => (serial, [])
      | first :: rest => (first, rest)
    set (rest, serial + 1)
    pure ⟨n % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

private def script (tickets : Tickets) (values : List Nat) : IO Unit :=
  tickets.atomically do modify fun (_, serial) => (values, serial)

private def assigned (address : Std.Net.SocketAddress) (tickets : Tickets)
    (name unit : String) (candidate : Bool) : Async Json := do
  script tickets [if candidate then 0 else 2 ^ 53 - 1]
  let result ← expect address "POST" "/v1/get_config" (assignmentBody name unit) 200
  let group ← text result "group_name"
  check (group == if candidate then "candidate" else "baseline") "scripted assignment"
  check (result.getObjValD "value" == object [("label", .str (if candidate then "treatment" else "control"))])
    "assignment parameter payload"
  pure result

private def clientError (address : Std.Net.SocketAddress) (method target : String)
    (body : Json) : Async Unit := do
  let result ← request address method target body.compress
  check (400 ≤ result.status && result.status < 500)
    s!"expected client refusal for {target}, got {result.status}: {result.body.compress}"

private def checkError (response : Response) (status : Nat) (code message : String) : IO Unit := do
  check (response.status == status) s!"{code}: expected {status}, got {response.status}"
  check (response.values "content-type" == ["application/json; charset=utf-8"]) s!"{code}: JSON Content-Type"
  check (response.body == (Experiments.failure status code message).json) s!"{code}: error response body"

private def protocol (address : Std.Net.SocketAddress) : Async Unit := do
  check ((← request address "GET" "/healthz" "" none).status == 200) "health without credentials"
  for key in [none, some "fixture-api-kex"] do
    let refused ← request address "POST" "/v1/get_config" "{}" key
    checkError refused 401 "invalid_api_key" "invalid API key"
    check (refused.values "www-authenticate" == ["ApiKey realm=\"experiments\", header=\"statsig-api-key\""])
      "401 must challenge for the configured API key header"
  checkError (← request address "GET" "/v1%2fget_config") 400 "invalid_target" "invalid path segment"
  checkError (← request address "GET" "/unknown") 404 "not_found" "endpoint not found"
  for target in ["/console/v1/experiments", "/v1/get_config", "/v1/log_event"] do
    let refused ← request address "GET" target
    checkError refused 405 "method_not_allowed" "the HTTP method is not supported for this endpoint"
    check (refused.values "allow" == ["POST"]) s!"{target} must allow POST"
  for target in ["/healthz", resultPath "example"] do
    let refused ← request address "POST" target "{}"
    checkError refused 405 "method_not_allowed" (if target == "/healthz" then "method not allowed"
      else "the HTTP method is not supported for this endpoint")
    check (refused.values "allow" == ["GET"]) s!"{target} must allow GET"
  checkError (← request address "POST" "/v1/get_config" "{") 400 "invalid_json" "invalid JSON"
  checkError (← request address "POST" "/v1/get_config" "{}" (some "fixture-api-key") "text/plain")
    415 "unsupported_media_type" "application/json required"
  check ((← request address "POST" "/v1/get_config" "" (some "fixture-api-key")
      "application/json" (some (1024 * 1024 + 1))).status == 413)
    "oversized content length refused before receiving the body"
  clientError address "POST" "/console/v1/experiments" (createBody "invalid" |>.setObjVal! "alpha" (.str "0"))
  clientError address "POST" "/console/v1/experiments" (createBody "invalid" |>.setObjVal! "bound" (.str "1/0"))
  clientError address "POST" "/console/v1/experiments" (createBody "invalid" |>.setObjVal! "margin" (.str "1"))
  clientError address "POST" "/console/v1/experiments" (createBody "invalid" |>.setObjVal! "maxAdmitted" (toJson (0 : Nat)))
  discard <| expect address "POST" "/v1/get_config" (assignmentBody "unknown" "unit") 404
  let payloadStart := "{\"name\":\"resource-input\",\"metricName\":\"conversion\",\"baseline\":{},\"candidate\":{\"value\":"
  let nested := String.ofList (List.replicate 129 '[') ++ "0" ++ String.ofList (List.replicate 129 ']')
  for token in ["1e1000000000", "1e-1000000000", "1e+1000000000",
      String.ofList (List.replicate 129 '9'), nested] do
    let response ← request address "POST" "/console/v1/experiments" (payloadStart ++ token ++ "}}")
    check (response.status == 400) "hostile JSON is rejected promptly over HTTP"
  for source in ["1e1000000000", "1e-1000000000"] do
    discard <| expect address "POST" "/console/v1/experiments"
      (createBody "resource-input" |>.setObjVal! "bound" (.str source)) 400
  discard <| expect address "POST" "/v1/get_config" (assignmentBody "resource-input" "unit") 404

private def create (address : Std.Net.SocketAddress) (name : String) (maximum : Nat := 100) : Async String := do
  let response ← expect address "POST" "/console/v1/experiments" (createBody name maximum) 201
  text (response.getObjValD "data") "id"

/-- A framing error can reach the client while the handler is still running.
Wait for both before checking the ticket source and persistent enrollment. -/
private def framing (backend : Experiments.Backend) (address : Std.Net.SocketAddress)
    (tickets : Tickets) : Async Unit := do
  let id ← create address "framing"
  let before ← results address id
  let app := Experiments.Http.application backend "fixture-api-key"
  let finished : Std.Channel Nat ← Std.Channel.new
  let handler := Std.Http.Server.Handler.ofFn fun request => do
    let reply ← Std.Http.Server.Handler.onRequest app request
    discard <| finished.send reply.line.status.toCode.toNat
    return reply
  let server ← Std.Http.Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
    handler Experiments.Http.config
  try
    let some listener := server.localAddr | throw (IO.userError "listener has no address")
    let send (route framing payload : String) := exchange listener
      (s!"{route} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n" ++
       s!"statsig-api-key: fixture-api-key\r\nContent-Type: application/json\r\n{framing}\r\n\r\n{payload}")
      (halfClose := true)
    let assign := "POST /v1/get_config"
    let body := (assignmentBody "framing" "u1").compress
    let fixed := s!"Content-Length: {body.toUTF8.size + 1}"
    let chunked := "Transfer-Encoding: chunked"
    let chunk := s!"{String.ofList (Nat.toDigits 16 body.toUTF8.size)}\r\n{body}\r\n"
    for (label, route, header, payload, status) in [
        ("short body", assign, fixed, body, 400),
        ("missing last chunk", assign, chunked, chunk, 400),
        ("oversized chunk", assign, chunked, chunk ++ "100001\r\n", 413),
        ("invalid trailer", assign, chunked, chunk ++ "0\r\nHost: forbidden\r\n\r\n", 400),
        ("short health body", "GET /healthz", "Content-Length: 1", "", 400),
        ("short GET body", s!"GET {resultPath id}", fixed, body, 400)] do
      let draws ← tickets.atomically get
      let response ← send route header payload
      check (response.status == status) s!"{label}: expected {status}, got {response.status}"
      let outcome ← Selectable.one #[
        .case finished.recvSelector pure,
        .case (← Selector.sleep 5000) fun _ => throw (IO.userError s!"{label}: handler did not finish")]
      check ((← tickets.atomically get) == draws) s!"{label}: engine consumed tickets"
      check ((← results address id) == before) s!"{label}: database state changed"
      check (outcome == 400) s!"{label}: handler did not reject the body"
    let accepted ← send assign chunked (chunk ++ "0\r\n\r\n")
    check (accepted.status == 200 && (← count (← results address id) "enrolled") == 1)
      "complete chunked request enrolls the same unit"
  finally server.shutdownAndWait

/-- Repeat the lifecycle fixture's assignments, delivering all outcomes in one
reversed batch with a duplicate. Database and evaluation identities are fresh. -/
private def reorderedResults (address : Std.Net.SocketAddress) (tickets : Tickets)
    (expected : Json) : Async Unit := do
  let name := "reordered"
  let id ← create address name
  let mut batch := []
  for i in [:16] do
    let unit := s!"u{i}"
    discard <| assigned address tickets name unit (i != 1 && i < 12)
    let score := if i == 1 || i == 3 then "0" else "1"
    batch := event name unit score :: batch
  discard <| expect address "POST" "/v1/log_event" (events (event name "u2" "2/2" :: batch)) 200
  let actual ← results address id
  for field in ["admitted", "pending", "prefixDigest", "components", "evidence", "decision"] do
    check (actual.getObjValD field == expected.getObjValD field) s!"reordered result: {field}"
  for field in ["prefixLength", "evidence", "decision"] do
    check ((actual.getObjValD "terminalEvaluation").getObjValD field ==
      (expected.getObjValD "terminalEvaluation").getObjValD field) s!"reordered stop: {field}"

private def lifecycle (address : Std.Net.SocketAddress) (tickets : Tickets) : Async (String × Json × Json × String) := do
  let decimalCreated ← expectRaw address "POST" "/console/v1/experiments" decimalSource 201
  let decimalId ← text (decimalCreated.getObjValD "data") "id"
  let decimalRetried ← expectRaw address "POST" "/console/v1/experiments" decimalSource 200
  let nested ← value ((decimalRetried.getObjValD "data").getObjValD "candidate"
    |>.getObjValD "nested" |>.getArrVal? 1)
  check ((← value (nested.getObjVal? "zero")) == toJson (0 : Nat))
    "nested high-exponent zero reads back as a JSON number after registration"
  check ((← text (decimalRetried.getObjValD "data") "id") == decimalId)
    "nested decimal parameters compare by exact numeric value after persistence"
  discard <| expectRaw address "POST" "/console/v1/experiments" (decimalSource "2.00") 409
  script tickets [0, 0, 0xabcd]
  let id ← create address "main"
  let createdAgain ← expect address "POST" "/console/v1/experiments" (createBody "main") 200
  check ((← text (createdAgain.getObjValD "data") "id") == id) "registration retry preserves identity"
  discard <| expect address "POST" "/console/v1/experiments"
    (createBody "main" |>.setObjVal! "alpha" (.str "1/10")) 409
  for invalid in ["not-a-uuid", "00000000-0000-0000-0000-00000000000g"] do
    let refused ← expect address "GET" (resultPath invalid) .null 404
    check ((← text (refused.getObjValD "error") "code") == "not_found") "malformed UUID refusal"
  check (id.toUpper != id.toLower) "fixture UUID contains hex letters"
  let initial ← results address id.toLower
  check ((← results address id.toUpper) == initial) "UUID lookup accepts uppercase and lowercase hex"
  check ((← count initial "prefixLength") == 0) "new experiment is empty"
  check ((← text initial "decision") == "continue") "new experiment continues"
  check ((← text initial "methodology") == "savi" && (← text initial "threshold") == "20")
    "results label their evidence method and rejection threshold"
  let first ← assigned address tickets "main" "u0" true
  discard <| assigned address tickets "main" "u1" false
  discard <| assigned address tickets "main" "u2" true
  let retried ← expect address "POST" "/v1/get_config" (assignmentBody "main" "u0") 200
  check (retried == first) "assignment retry is stable"
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u2" "1"]) 200
  check ((← count (← results address id) "prefixLength") == 0) "later outcome waits for earlier ordinal"
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u2" "2/2"]) 200
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u1" "0"]) 200
  check ((← count (← results address id) "prefixLength") == 0) "zero outcome waits in ordinal prefix"
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u0" "1"]) 200
  let drained ← results address id
  check ((← count drained "prefixLength") == 3) "completed ordinal prefix is drained"
  check ((← text drained "evidence") == "581/256") "exact evidence for two candidate successes and one baseline zero"
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u2" "0"]) 409
  check ((← results address id) == drained) "conflicting retry changes no state"
  discard <| assigned address tickets "main" "u3" true
  let beforeBatch ← results address id
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u3" "2"]) 400
  discard <| expect address "POST" "/v1/log_event"
    (events [event "main" "u3" "1", event "main" "missing" "1"]) 409
  check ((← results address id) == beforeBatch) "failed batch does not partially admit"
  discard <| expect address "POST" "/v1/log_event" (events [event "main" "u3" "0"]) 200
  check ((← count (← results address id) "prefixLength") == 4) "failed batch rolled back its score"
  clientError address "GET" (resultPath id ++ "&cuped=true") .null
  clientError address "GET" (s!"/console/v1/experiments/{id}/pulse_metric_result?control=candidate&test=baseline&metricID=conversion") .null
  clientError address "POST" "/v1/log_event" (events [event "main" "u0" "bad-number"])
  clientError address "POST" "/v1/log_event"
    (events [event "main" "u0" "1" |>.setObjVal! "eventName" (.str "wrong-metric")])
  for index in [4:12] do
    let unit := s!"u{index}"
    discard <| assigned address tickets "main" unit true
  for index in [12:16] do
    discard <| assigned address tickets "main" s!"u{index}" false
  for index in [4:12] do
    let unit := s!"u{index}"
    discard <| expect address "POST" "/v1/log_event" (events [event "main" unit "1"]) 200
  let peak ← results address id
  check ((← count peak "prefixLength") == 12) "completed prefix excludes pending units"
  check ((← text peak "decision") == "rejectNull") "evidence crosses registered rejection threshold"
  discard <| expect address "POST" "/v1/get_config" (assignmentBody "main" "late") 409
  for index in [12:16] do
    discard <| expect address "POST" "/v1/log_event" (events [event "main" s!"u{index}" "1"]) 200
  let terminal ← results address id
  check ((← count terminal "prefixLength") == 16) "all finalized units admitted"
  let evidence ← value (Experiments.decodeRat (terminal.getObjValD "evidence"))
  check (decide (evidence < 20)) "later baseline successes reduce evidence below the threshold"
  check ((← text terminal "decision") == "rejectNull") "the first terminal decision remains absorbing"
  let firstTerminal := terminal.getObjValD "terminalEvaluation"
  let terminalEvidence ← value (Experiments.decodeRat (firstTerminal.getObjValD "evidence"))
  check (decide (terminalEvidence ≥ 20)) "terminal evaluation records evidence at the crossing"
  check ((← count firstTerminal "prefixLength") < (← count terminal "prefixLength"))
    "terminal evaluation precedes the later evidence decline"
  check ((← text firstTerminal "decision") == "rejectNull") "terminal evaluation records the rejection"
  check ((← results address id) == terminal) "results read is stable and has no evaluation side effect"
  check ((← expect address "POST" "/v1/get_config" (assignmentBody "main" "u0") 200) == first)
    "assignment remains stable after evidence changes"
  let exhaustedId ← create address "exhausted" 1
  discard <| assigned address tickets "exhausted" "zero" false
  discard <| expect address "POST" "/v1/log_event" (events [event "exhausted" "zero" "0"]) 200
  check ((← text (← results address exhaustedId) "decision") == "exhausted")
    "limit without evidence reports exhausted"
  discard <| expect address "POST" "/v1/get_config" (assignmentBody "exhausted" "late") 409
  reorderedResults address tickets terminal
  pure (id, first, terminal, decimalId)

private def concurrent (left right : Std.Net.SocketAddress) : Async Unit := do
  let same := (createBody "create-race").compress
  let a ← Async.toIO (request left "POST" "/console/v1/experiments" same)
  let b ← Async.toIO (request right "POST" "/console/v1/experiments" same)
  let first ← Async.ofAsyncTask a
  let second ← Async.ofAsyncTask b
  check ((first.status == 201 && second.status == 200) ||
      (first.status == 200 && second.status == 201)) "concurrent equivalent creates register once"
  check ((← text (first.body.getObjValD "data") "id") ==
      (← text (second.body.getObjValD "data") "id")) "concurrent registration returns one identity"
  let original := createBody "definition-race"
  let changed := original.setObjVal! "alpha" (.str "1/10")
  let a ← Async.toIO (request left "POST" "/console/v1/experiments" original.compress)
  let b ← Async.toIO (request right "POST" "/console/v1/experiments" changed.compress)
  let first ← Async.ofAsyncTask a
  let second ← Async.ofAsyncTask b
  check ((first.status == 201 && second.status == 409) ||
      (first.status == 409 && second.status == 201)) "concurrent differing creates refuse one definition"
  let id ← create left "race"
  let a ← Async.toIO (expect left "POST" "/v1/get_config" (assignmentBody "race" "unit") 200)
  let b ← Async.toIO (expect right "POST" "/v1/get_config" (assignmentBody "race" "unit") 200)
  let first ← Async.ofAsyncTask a
  let second ← Async.ofAsyncTask b
  check (first == second) "two API instances return one persistent assignment"
  let a ← Async.toIO (expect left "POST" "/v1/log_event" (events [event "race" "unit" "0"]) 200)
  let b ← Async.toIO (expect right "POST" "/v1/log_event" (events [event "race" "unit" "0"]) 200)
  discard <| Async.ofAsyncTask a
  discard <| Async.ofAsyncTask b
  check ((← count (← results left id) "prefixLength") == 1) "concurrent outcome retries admit once"

private structure Options where
  url : String
  migrations : Array String

private def parseMigrations (url : String) (paths : Array String) : List String → Except String Options
  | [] => .ok { url, migrations := paths }
  | "--migration" :: path :: rest => parseMigrations url (paths.push path) rest
  | _ => .error "usage: experiments_live --url URL|- [--migration PATH ...]"

private def options : List String → Except String Options
  | "--url" :: url :: rest => parseMigrations url #[] rest
  | _ => .error "usage: experiments_live --url URL|- [--migration PATH ...]"

private def install (options : Options) : Async Unit := do
  let paths := options.migrations.toList
  let first :: _ := paths | throw (IO.userError "missing SAVI migration paths")
  let raw ← Pg.connectUri options.url
  try
    -- The catalog requires savi.studies, which the first migration alone does not create.
    let failed ← try
      Experiments.Server.migrate raw [first]
      pure false
    catch _ => pure true
    check failed "catalog installation requires the SAVI tables"
    let .ok #[schemas] ← raw.query "select nspname from pg_namespace where nspname in ('savi', 'savi_experiments')"
      | throw (IO.userError "checking migration rollback failed")
    check schemas.rows.isEmpty "failed catalog installation rolls back both schemas"
    Experiments.Server.migrate raw paths
  finally raw.close

private def start (backend : Experiments.Backend) : Async (Std.Http.Server × Std.Net.SocketAddress) := do
  let server ← Std.Http.Server.serve
    (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
    (Experiments.Http.application backend "fixture-api-key") Experiments.Http.config
  let some address := server.localAddr | throw (IO.userError "listener has no address")
  pure (server, address)

private def run (options : Options) : Async Unit := do
  let tickets ← Std.Mutex.new (([] : List Nat), 1)
  install options
  let connect := Experiments.Backend.open options.url (draw tickets)
  let backend ← value (← connect)
  let (id, first, terminal, decimalId) ← try
    let second ← value (← connect)
    try
      let (server, address) ← start backend
      try
        let (otherServer, otherAddress) ← start second
        try
          protocol address
          framing backend address tickets
          let saved ← lifecycle address tickets
          concurrent address otherAddress
          let .ok report ← (Savi.Store.check backend.conn ⟨saved.1⟩).run
            | throw (IO.userError "SAVI store check failed")
          check report.all "API writes preserve shipped store checks"
          pure saved
        finally otherServer.shutdownAndWait
      finally server.shutdownAndWait
    finally second.conn.close
  finally backend.conn.close
  let restarted ← value (← connect)
  try
    let (server, address) ← start restarted
    try
      let decimalRetried ← expectRaw address "POST" "/console/v1/experiments" decimalSource 200
      check ((← text (decimalRetried.getObjValD "data") "id") == decimalId)
        "nested decimal parameters remain retryable after restart"
      let assignedAgain ← expect address "POST" "/v1/get_config" (assignmentBody "main" "u0") 200
      check (assignedAgain == first) "assignment and catalog survive server restart"
      check ((← results address id) == terminal) "evidence and decision survive server restart"
      discard <| expect address "POST" "/v1/log_event" (events [event "main" "u0" "1"]) 200
      check ((← results address id) == terminal) "outcome idempotency survives server restart"
    finally server.shutdownAndWait
  finally restarted.conn.close
  IO.println "PASS: experiment API live HTTP, exact evidence, atomicity, concurrency, and restart"

end Test.Experiments.Live

def main (args : List String) : IO UInt32 := do
  match Test.Experiments.Live.options args with
  | .error error => IO.eprintln error; pure 2
  | .ok options =>
    try
      let url ← if options.url == "-" then do
        pure (← (← IO.getStdin).getLine).trimAsciiEnd.toString
      else pure options.url
      (Test.Experiments.Live.run { options with url }).block
      pure 0
    catch error =>
      IO.eprintln s!"FAIL: {error}"
      pure 1
