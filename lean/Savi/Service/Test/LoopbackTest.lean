import Savi.Service.Http
import Test.Scripts

/-!
The loopback test of the HTTP binding: the application over the in-memory
runtime is served on `127.0.0.1` at a port the system chooses, and a minimal
HTTP/1.1 client over TCP sockets, framing each request by hand on a fresh
connection and parsing each response with the toolchain's HTTP/1.1 machine
in client mode, drives a scored study through the seven routes: `Register`,
`Enroll`, `Score`, `Admit`, `Evaluate` and `Resume` for a first unit,
the same for a second, whose evaluation rejects the null, and `Read` of the
terminal study, with the exact rationals of the component wealths and the
evidence asserted from the decoded bodies and from the raw text. Then the
refusals: a foreign value digest at `Score` (before the runtime, which
would refuse the repeated score), a predictable stake policy at `Register`,
constant grids above the service's exponent and aggregate cost bounds,
an evaluation at the terminal prefix, a study that is not registered, three
malformed bodies, a path that is none of the seven and a method other than
`POST`, each answered with the status and the code of the binding's
contract. The server is stopped at the end. Every failed assertion is
printed and the process exits nonzero; a connection that never answers
fails through the test's timeout.
-/

open Savi Savi.Service Savi.Service.Http Savi.Store.Json Savi.Service.Json Savi.Scripts
open Lean (Json)
open Std.Async (Async)
open Std.Http.Protocol

/-- The failed assertions. -/
abbrev Failures := IO.Ref (Array String)

/-- Records `name` as failed unless `ok`. -/
def check (f : Failures) (name : String) (ok : Bool) : Async Unit :=
  unless ok do (f.modify (·.push name) : IO Unit)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (f : Failures) (name : String) (actual expected : α) : Async Unit :=
  unless actual == expected do
    (f.modify (·.push s!"{name}: expected {repr expected}, got {repr actual}") : IO Unit)

/-- Whether a text contains another. -/
def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

/-! ### The served runtime -/

/-- The ticket source of the test: scripted values first, then a counter. -/
abbrev Tickets := StateM (List Nat × Nat)

instance : TicketSource Tickets where
  draw := do
    let (scripted, counter) ← get
    match scripted with
    | t :: rest =>
      set (rest, counter)
      pure ⟨t % 2 ^ 53, Nat.mod_lt _ (by decide)⟩
    | [] =>
      set (([] : List Nat), counter + 1)
      pure ⟨counter % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

/-- The in-memory runtime over the test ticket source, with rational
outcomes. -/
abbrev Run := InMemory Rat Tickets

/-- One call through the in-memory runtime held in a reference: the store
and the ticket state before, the store after on success and the store
before on a refusal, as `InMemory.run` returns them; calls are serialized by
the reference. -/
def runInMemory (host : Host Rat) (ref : IO.Ref (Store × (List Nat × Nat))) {α : Type}
    (x : Run α) : IO (Except Savi.Service.Error α) :=
  ref.modifyGet fun (st, ts) =>
    let (r, ts') := (InMemory.run x host st).run ts
    match r with
    | .ok (a, st') => (.ok a, (st', ts'))
    | .error e => (.error (Savi.Service.Error.ofRuntime e), (st, ts'))

/-! ### The client -/

/-- A hand-framed HTTP/1.1 request with a JSON body on a connection that
closes after the response. -/
def frame (method path body : String) : ByteArray :=
  (s!"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\n" ++
    s!"Content-Length: {body.toUTF8.size}\r\nConnection: close\r\n\r\n{body}").toUTF8

/-- The response of one request over a fresh connection: its status and
its body, parsed with the toolchain's HTTP/1.1 machine in client mode. -/
def exchange (addr : Std.Net.SocketAddress) (method path body : String) :
    Async (Std.Http.Status × String) := do
  let client ← Std.Async.TCP.Socket.Client.mk
  client.connect addr
  client.send (frame method path body)
  let mut machine : H1.Machine .sending := { config := {}, reader := { state := .needStartLine } }
  let mut status : Option Std.Http.Status := none
  let mut received : ByteArray := .empty
  let mut finished := false
  while !finished do
    let (m, step) := machine.step
    machine := m
    for event in step.events do
      match event with
      | .endHeaders head => status := some (head : Std.Http.Response.Head).status
      | .failed err => throw (IO.userError (toString err))
      | _ => pure ()
    if status.isSome then
      let mut pulling := true
      while pulling do
        let (m, pulled) := machine.pullBody
        machine := m
        match pulled with
        | some p =>
          received := received ++ p.chunk.data
          if p.final then
            finished := true
            pulling := false
        | none => pulling := false
    if !finished then
      match ← client.recv? 65536 with
      | some bytes => machine := machine.feed bytes
      | none =>
        machine := machine.noMoreInput
        if status.isNone then throw (IO.userError "the connection closed before a status line")
        finished := true
  match status with
  | some s => pure (s, String.fromUTF8! received)
  | none => throw (IO.userError "no status line was received")

/-- The body of a response decoded as a value, or a failure of the test. -/
def decodeBody {α : Type} (dec : Json → Except String α) (body : String) : Async α :=
  match Json.parse body >>= dec with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"the body does not decode: {e}: {body}")

/-- The code of a refusal body. -/
def codeOf (body : String) : Async String := do
  let e ← decodeBody Savi.Service.Error.fromJson? body
  pure e.code

/-- A `POST` of a JSON body. -/
def post (addr : Std.Net.SocketAddress) (path body : String) : Async (Std.Http.Status × String) :=
  exchange addr "POST" path body

/-- A `POST` of a request value's untagged object. -/
def send (addr : Std.Net.SocketAddress) (r : Request) : Async (Std.Http.Status × String) :=
  post addr (Call.path r.call) r.untagged.compress

/-! ### The scenario -/

/-- `Register`, then `Enroll`, `Score`, `Admit` and `Evaluate` of the first
unit: the study and the first evaluation. -/
def firstUnit (f : Failures) (addr : Std.Net.SocketAddress) : Async (StudyId × Evaluation) := do
  let (s1, b1) ← send addr (.register ⟨scoredSpec⟩)
  checkEq f "register: status" s1 .ok
  let registered ← decodeBody RegisterResponse.fromJson? b1
  let id := registered.study
  checkEq f "register: identity is canonical uuid text" id.value.length 36
  let (s2, b2) ← send addr (.enroll ⟨id, unit "u1", plain⟩)
  checkEq f "enroll u1: status" s2 .ok
  let en1 ← decodeBody EnrollResponse.fromJson? b2
  checkEq f "enroll u1: enrollment" en1.enrollment ⟨0, unit "u1", ⟨1003, by decide⟩, true, none, none⟩
  let (s3, b3) ← send addr (.score ⟨id, unit "u1", none, 5, digest0⟩)
  checkEq f "score u1: status" s3 .ok
  checkEq f "score u1: body" b3 "{}"
  let _ ← decodeBody ScoreResponse.fromJson? b3
  let (s4, b4) ← send addr (.admit ⟨id, unit "u1"⟩)
  checkEq f "admit u1: status" s4 .ok
  checkEq f "admit u1: admitted" (← decodeBody AdmitResponse.fromJson? b4) ⟨none⟩
  let (s5, b5) ← send addr (.evaluate ⟨id, holds⟩)
  checkEq f "evaluate 1: status" s5 .ok
  let e5 := (← decodeBody EvaluateResponse.fromJson? b5).evaluation
  checkEq f "evaluate 1: prefix length" e5.prefixLength 1
  checkEq f "evaluate 1: components" e5.components [2, 3 / 2]
  checkEq f "evaluate 1: evidence" e5.evidence (7 / 4)
  checkEq f "evaluate 1: decision" e5.decision .continue
  checkEq f "evaluate 1: verdicts" e5.verdicts holds
  checkEq f "evaluate 1: prefix digest" e5.prefixDigest (digest [.scored 2])
  checkEq f "evaluate 1: runtime digest" e5.runtimeDigest runtimeDigest
  check f "evaluate 1: evidence text" (contains b5 "\"evidence\":{\"den\":\"4\",\"num\":\"7\"}")
  pure (id, e5)

/-- `Resume` after the first evaluation, then the second unit, whose
evaluation rejects the null: the second evaluation. -/
def secondUnit (f : Failures) (addr : Std.Net.SocketAddress) (id : StudyId) (e5 : Evaluation) :
    Async Evaluation := do
  let (s6, b6) ← send addr (.resume ⟨id⟩)
  checkEq f "resume 1: status" s6 .ok
  checkEq f "resume 1: the stored evaluation" (← decodeBody ResumeResponse.fromJson? b6).evaluation e5
  let (s7, b7) ← send addr (.enroll ⟨id, unit "u2", plain⟩)
  checkEq f "enroll u2: status" s7 .ok
  let en2 ← decodeBody EnrollResponse.fromJson? b7
  checkEq f "enroll u2: enrollment" en2.enrollment ⟨1, unit "u2", ⟨1010, by decide⟩, true, none, none⟩
  let (s7b, b7b) ← send addr (.score ⟨id, unit "u2", none, 1, digest0⟩)
  checkEq f "score u2: status" s7b .ok
  checkEq f "score u2: body" b7b "{}"
  let (s7c, b7c) ← send addr (.admit ⟨id, unit "u2"⟩)
  checkEq f "admit u2: status" s7c .ok
  checkEq f "admit u2: admitted" (← decodeBody AdmitResponse.fromJson? b7c) ⟨none⟩
  let (s8, b8) ← send addr (.evaluate ⟨id, holds⟩)
  checkEq f "evaluate 2: status" s8 .ok
  let e8 := (← decodeBody EvaluateResponse.fromJson? b8).evaluation
  checkEq f "evaluate 2: prefix length" e8.prefixLength 2
  checkEq f "evaluate 2: components" e8.components [3, 15 / 8]
  checkEq f "evaluate 2: evidence" e8.evidence (39 / 16)
  checkEq f "evaluate 2: decision" e8.decision .rejectNull
  checkEq f "evaluate 2: prefix digest" e8.prefixDigest (digest [.scored 2, .scored 1])
  check f "evaluate 2: evidence text" (contains b8 "\"evidence\":{\"den\":\"16\",\"num\":\"39\"}")
  check f "evaluate 2: decision text" (contains b8 "\"decision\":\"rejectNull\"")
  pure e8

/-- `Resume` after the second evaluation and `Read` of the terminal
study. -/
def terminalStudy (f : Failures) (addr : Std.Net.SocketAddress) (id : StudyId)
    (e5 e8 : Evaluation) : Async Unit := do
  let (s9, b9) ← send addr (.resume ⟨id⟩)
  checkEq f "resume 2: status" s9 .ok
  checkEq f "resume 2: the stored evaluation" (← decodeBody ResumeResponse.fromJson? b9).evaluation e8
  let (s10, b10) ← send addr (.read ⟨id⟩)
  checkEq f "read: status" s10 .ok
  let view := (← decodeBody ReadResponse.fromJson? b10).view
  checkEq f "read: status of the study" view.study.status .terminal
  checkEq f "read: terminal evaluation" view.study.terminalEvaluation (some e8.id)
  checkEq f "read: specification" view.study.specification scoredSpec
  checkEq f "read: specification digest" view.study.specificationDigest (specificationDigest scoredSpec)
  checkEq f "read: score digest" view.study.scoreDigest digest0
  checkEq f "read: identity" view.study.id id
  checkEq f "read: enrollment ordinals" (view.enrollments.map Enrollment.ordinal) [0, 1]
  checkEq f "read: score values" (view.scores.map Score.value) [2, 1]
  checkEq f "read: clipped" (view.scores.map Score.clipped) [true, false]
  checkEq f "read: admission positions" (view.admissions.map Admission.position) [0, 1]
  checkEq f "read: exclusions" view.exclusions []
  checkEq f "read: evaluations" view.evaluations [e5, e8]

/-- The refusals of the dispatch and of the runtime, each answered 422 with
its code. -/
def refusals (f : Failures) (addr : Std.Net.SocketAddress) (id : StudyId) : Async Unit := do
  let (s11, b11) ← send addr (.score ⟨id, unit "u2", none, 1, digest1⟩)
  checkEq f "foreign digest: status" s11 .unprocessableEntity
  checkEq f "foreign digest: code" (← codeOf b11) "scoreDigestMismatch"
  let (_, b11b) ← send addr (.read ⟨id⟩)
  checkEq f "foreign digest: nothing scored"
    ((← decodeBody ReadResponse.fromJson? b11b).view.scores.length) 2
  let (s12, b12) ← send addr (.register ⟨predictableSpec⟩)
  checkEq f "predictable policy: status" s12 .unprocessableEntity
  checkEq f "predictable policy: code" (← codeOf b12) "predictablePolicy"
  let (s13, b13) ← send addr (.evaluate ⟨id, holds⟩)
  checkEq f "terminal prefix: status" s13 .unprocessableEntity
  checkEq f "terminal prefix: code" (← codeOf b13) "alreadyEvaluated"
  let (s14, b14) ← send addr (.read ⟨⟨"00000000-0000-4000-8000-000000000000"⟩⟩)
  checkEq f "unknown study: status" s14 .unprocessableEntity
  checkEq f "unknown study: code" (← codeOf b14) "unknownStudy"

/-- The binding's own answers: malformed bodies, a path that is none of the
seven and a method other than `POST`. -/
def transport (f : Failures) (addr : Std.Net.SocketAddress) (id : StudyId) : Async Unit := do
  let (s15, b15) ← post addr "/register" "{\"specification\":1}"
  checkEq f "malformed specification: status" s15 .badRequest
  checkEq f "malformed specification: code" (← codeOf b15) "malformedRequest"
  let (s15b, b15b) ← post addr "/score"
    s!"\{\"study\":\"{id.value}\",\"unit\":\"u1\",\"arm\":null,\"value\":\{\"num\":\"1\",\"den\":\"0\"},\"valueDigest\":\"{digest0.toHexString}\"}"
  checkEq f "zero denominator: status" s15b .badRequest
  checkEq f "zero denominator: code" (← codeOf b15b) "malformedRequest"
  let (s15c, b15c) ← post addr "/enroll" "not json"
  checkEq f "not json: status" s15c .badRequest
  checkEq f "not json: code" (← codeOf b15c) "malformedRequest"
  let (s15d, b15d) ← post addr "/register" (String.ofList (List.replicate 40 '['))
  checkEq f "deep nesting: status" s15d .badRequest
  checkEq f "deep nesting: code" (← codeOf b15d) "malformedRequest"
  let (s15e, b15e) ← post addr "/read" "{\"study\":1e999999999}"
  checkEq f "exponent: status" s15e .badRequest
  checkEq f "exponent: code" (← codeOf b15e) "malformedRequest"
  let (s16, b16) ← post addr "/nowhere" "{}"
  checkEq f "unknown route: status" s16 .notFound
  checkEq f "unknown route: code" (← codeOf b16) "unknownRoute"
  let (s16b, b16b) ← exchange addr "GET" "/register" ""
  checkEq f "method not allowed: status" s16b .methodNotAllowed
  checkEq f "method not allowed: code" (← codeOf b16b) "methodNotAllowed"

/-- Constant-grid admission through the wire: the exponent boundary
registers, while excess exponents and aggregate costs are refused with 422. -/
def gridAdmission (f : Failures) (addr : Std.Net.SocketAddress) : Async Unit := do
  let boundary := { scoredSpec with stakes := .constantGrid [1024] }
  let (boundaryStatus, body) ← send addr (.register ⟨boundary⟩)
  checkEq f "grid exponent boundary: status" boundaryStatus .ok
  let registered ← decodeBody RegisterResponse.fromJson? body
  let (_, readBody) ← send addr (.read ⟨registered.study⟩)
  checkEq f "grid exponent boundary: stored specification"
    (← decodeBody ReadResponse.fromJson? readBody).view.study.specification boundary
  for (name, exponents) in
      [("excessive exponent", [1025]),
       ("too many zero exponents", List.replicate 4097 0),
       ("mixed aggregate excess", [1024, 1024, 1024, 1021])] do
    let (status, refusal) ← send addr
      (.register ⟨{ scoredSpec with stakes := .constantGrid exponents }⟩)
    checkEq f s!"grid {name}: status" status .unprocessableEntity
    checkEq f s!"grid {name}: code" (← codeOf refusal) "stakeGridTooLarge"

/-- The seven routes driven through a scored study, then the refusals. -/
def scenario (f : Failures) (addr : Std.Net.SocketAddress) : Async Unit := do
  let (id, e5) ← firstUnit f addr
  let e8 ← secondUnit f addr id e5
  terminalStudy f addr id e5 e8
  refusals f addr id
  transport f addr id
  gridAdmission f addr

/-- Serves the application over the in-memory runtime, runs the scenario
against it and stops the server. -/
def run (f : Failures) : Async Unit := do
  let ref ← IO.mkRef (Store.initial [], (([] : List Nat), 1000))
  let app := Application.ofRuntime (runInMemory host ref)
  let server ← serve (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩) app
  let some addr := server.localAddr | throw (IO.userError "the server is not bound")
  try
    scenario f addr
  finally
    server.shutdownAndWait

def main : IO UInt32 := do
  let failures ← IO.mkRef (#[] : Array String)
  Async.block (run failures)
  let recorded ← failures.get
  if recorded.isEmpty then
    IO.println "loopback test passed"
    return 0
  for failure in recorded do
    IO.eprintln s!"FAIL {failure}"
  return 1
