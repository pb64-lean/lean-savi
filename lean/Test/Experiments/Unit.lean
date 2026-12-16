import experiments.Server

/-! Contract parsing tests for exact outcomes, fixed study settings, and finalized batches. -/

namespace Test.Experiments.Unit

open Lean

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def value {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok result => pure result
  | .error error => throw (IO.userError error)

private def rejected {α : Type} (result : Except String α) : Bool := !result.isOk

private def object (fields : List (String × Json)) : Json := Json.mkObj fields

private def createBody : Json := object [
  ("name", .str "trial"), ("metricName", .str "conversion"),
  ("baseline", object [("enabled", .bool false)]),
  ("candidate", object [("enabled", .bool true)])
]

private def event (name : String := "trial") : Json := object [
  ("eventName", .str "conversion"), ("user", object [("userID", .str "unit")] ),
  ("value", .str "1/3"),
  ("metadata", object [("configName", .str name), ("finalized", .bool true)])
]

private def batch (events : Array Json) : Json := object [("events", .arr events)]

private def serverOptions : IO Unit := do
  let defaults ← value (Experiments.Server.parseOptions [])
  check (defaults.host == "127.0.0.1" && defaults.port == 8080 &&
      !defaults.migrate && defaults.migrations.isEmpty && !defaults.help) "default listener options"
  let explicit ← value (Experiments.Server.parseOptions
    ["--migration", "first.sql", "--host", "127.0.0.2", "--port", "0", "--migration", "second.sql"])
  check (explicit.migrations == ["first.sql", "second.sql"] && !explicit.migrate &&
      explicit.host == "127.0.0.2" && explicit.port == 0) "explicit listener and ordered migrations"
  let bundled ← value (Experiments.Server.parseOptions ["--help", "--migrate", "--port", "65535"])
  check (bundled.help && bundled.migrate && bundled.migrations.isEmpty && bundled.port == 65535)
    "help, bundled migrations and maximum port"
  for args in [["--port"], ["--port", "-1"], ["--port", "65536"], ["--port", "x"],
      ["--host"], ["--unknown"], ["--migration"], ["--migration", "first.sql", "--migrate"],
      ["--migrate", "--migration", "first.sql"]] do
    check (rejected (Experiments.Server.parseOptions args)) s!"reject invalid listener options {args}"

private def exactNumbers : IO Unit := do
  for (source, expected) in [
      ("0.1", (1 / 10 : Rat)), ("-1.25", (-5 / 4 : Rat)),
      ("1e-6", (1 / 1000000 : Rat)), ("12345678901234567890", (12345678901234567890 : Rat))] do
    let json ← value (Json.parse source)
    check ((← value (Experiments.decodeRat json)) == expected) s!"exact JSON number {source}"
  check ((← value (Experiments.decodeRat (.str "6/8"))) == (3 / 4 : Rat)) "fraction normalization"
  let boundary := mkRat 1 (10 ^ 18)
  for source in ["1e-18", "10e-19", "1/1000000000000000000", "2/2000000000000000000"] do
    check ((← value (Experiments.decodeRat (.str source))) == boundary)
      s!"accept reduced denominator at the limit: {source}"
  check ((← value (Experiments.decodeRat (← value (Json.parse "10e-19")))) == boundary)
    "JSON number at the reduced denominator limit"
  let largest := toString (10 ^ 64 - 1 : Nat)
  check ((← value (Experiments.decodeRat (.str ("-" ++ largest)))) ==
    mkRat (-(10 ^ 64 - 1 : Int)) 1) "64-digit numerator is accepted"
  let hugeDenominator := "1/" ++ toString (10 ^ 200 : Nat)
  for json in [.str hugeDenominator, .str "1/1000000000000000001", .str "1e-30",
      ← value (Json.parse "1e-30"), .str "1e64", .str (toString (10 ^ 64 : Nat) ++ "/1")] do
    check (rejected (Experiments.decodeRat json)) s!"reject rational outside precision limits: {json.compress}"
  check (Experiments.rationalText (3 / 4) == "3/4") "fraction response text"
  check (Experiments.rationalText 0 == "0") "integer response text"
  for json in [.str "1/0", .str "1/-2", .str "NaN", .str "Infinity", .str "1/2/3",
      .str "1e-1000", .bool true, .null, .arr #[]] do
    check (rejected (Experiments.decodeRat json)) s!"reject invalid outcome {json.compress}"

private def guardedJson : IO Unit := do
  let nested (depth : Nat) :=
    String.ofList (List.replicate depth '[') ++ "0" ++ String.ofList (List.replicate depth ']')
  check ((Experiments.parseJson (nested 128)).isOk) "JSON nesting boundary is accepted"
  let digits := String.ofList (List.replicate 129 '9')
  for source in ["1e1000000000", "1e-1000000000", "1e+1000000000", digits, nested 129] do
    check (rejected (Experiments.parseJson source)) "hostile JSON is rejected before numeric construction"
  for source in ["1e1000000000", "1e-1000000000", "1e+1000000000", digits] do
    check (rejected (Experiments.decodeRat (.str source))) "hostile rational string is bounded"
  let quoted := Json.str (nested 200 ++ digits ++ "1e1000000000\\\"")
  check ((← value (Experiments.parseJson quoted.compress)) == quoted)
    "guard ignores braces and numeric syntax inside escaped strings"
  let decimal ← value (Experiments.parseJson "{\"nested\":[1.00,2.50,-0.0]}")
  let normalized ← value (Experiments.parseJson "{\"nested\":[1,2.5,0]}")
  let changed ← value (Experiments.parseJson "{\"nested\":[1,2.6,0]}")
  check (Experiments.jsonEquivalent decimal normalized) "numeric JSON equality ignores decimal representation"
  check (!Experiments.jsonEquivalent decimal changed) "numeric JSON equality preserves numeric differences"
  let zeroes ← value (Experiments.parseJson "{\"nested\":[0e-20,{\"signed\":-0e-20}],\"value\":12}")
  let normal := Experiments.normalizeJson zeroes
  check (normal.compress == "{\"nested\":[0,{\"signed\":0}],\"value\":12}")
    "nested decimal zeros serialize as integer zero"
  check ((← value (Experiments.parseJson normal.compress)) == normal) "normalized JSON round trip"

private def specifications : IO Unit := do
  let parsed ← value (Experiments.parseCreate createBody)
  check (parsed.name == "trial" && parsed.metricName == "conversion") "registered identities"
  check (parsed.spec.design == .assigned && parsed.spec.selection == .all) "assigned all-unit design"
  check (parsed.spec.allocation == some (.fixed (1 / 2))) "fixed half allocation"
  check (parsed.spec.stakes == .constantGrid [0, 1, 2, 3]) "constant stake grid"
  check (parsed.spec.alpha == 1 / 20 && parsed.spec.bound == 1 && parsed.spec.margin == 0)
    "registered numerical defaults"
  check (parsed.spec.validate.isOk) "default specification is valid"
  for (field, invalid) in [
      ("name", .str "x"), ("metricName", .str "bad name"),
      ("baseline", .arr #[]), ("candidate", .null),
      ("alpha", .str "0"), ("alpha", .str "1"), ("bound", .str "0"),
      ("margin", .str "-1"), ("margin", .str "1"),
      ("maxAdmitted", toJson (0 : Nat)), ("maxAdmitted", toJson (2 ^ 63 : Nat)),
      ("minAdmitted", toJson (1001 : Nat)), ("minAdmitted", .str "1/2"),
      ("sequentialTesting", .bool true)] do
    check (rejected (Experiments.parseCreate (createBody.setObjVal! field invalid)))
      s!"reject invalid specification {field}={invalid.compress}"
  let nulParams := object [("nested", .arr #[object [("value", .str (String.singleton '\x00'))]])]
  check (rejected (Experiments.parseCreate (createBody.setObjVal! "candidate" nulParams)))
    "NUL in nested variant JSON is not representable by PostgreSQL"

private def ingestion : IO Unit := do
  let parsed ← value (Experiments.parseEvents (batch #[event]))
  check (parsed.length == 1) "one finalized event"
  let first :: _ := parsed | throw (IO.userError "missing parsed event")
  check (first.configName == "trial" && first.metricName == "conversion" && first.unit.value == "unit")
    "event attribution"
  check (first.value == 1 / 3) "event rational value"
  let pending := event |>.setObjVal! "metadata" (object [("configName", .str "trial"), ("finalized", .bool false)])
  let undeclared := event |>.setObjVal! "metadata" (object [("configName", .str "trial")])
  for body in [batch #[], batch #[pending], batch #[undeclared], batch #[event, event "other"],
      batch (Array.replicate 101 event), batch #[event |>.setObjVal! "value" (.str "1/0")],
      batch #[event |>.setObjVal! "user" (object [("userID", .str "")])]] do
    check (rejected (Experiments.parseEvents body)) s!"reject invalid event batch {body.compress}"
  check ((Experiments.parseConfig (object [
      ("configName", .str "trial"), ("user", object [("userID", .str "unit")])])).isOk)
    "configuration lookup"
  check (rejected (Experiments.parseConfig (object [
      ("configName", .str "trial"), ("user", object [("userID", .str "unit"), ("email", .str "unsupported")])])))
    "unsupported targeting attributes are explicit refusals"

private def httpContracts : IO Unit := do
  let same := Experiments.Http.constantTimeEqual
  check (same "clé-123" "clé-123" && same "" "") "equal UTF-8 byte sequences"
  for (expected, supplied) in [("abcd", "xbcd"), ("abcd", "abce"), ("abcd", "bacd"),
      ("clé", "clè"), ("key", "key\x00"), ("key\x00", "key")] do
    check (!same expected supplied) "key comparison detects byte and length differences"
  let reply := Experiments.failure 401 "invalid_api_key" "invalid API key"
  check (reply.status == 401 && reply.json == object [
    ("error", object [("code", .str "invalid_api_key"), ("message", .str "invalid API key")])])
    "API errors carry a code and message inside the error object"
  for (refusal, header) in [
      (reply, "www-authenticate: ApiKey realm=\"experiments\", header=\"statsig-api-key\""),
      (Experiments.methodNotAllowed "GET" "method not allowed", "allow: GET"),
      (Experiments.methodNotAllowed "POST" "method not allowed", "allow: POST")] do
    let response ← (Experiments.Http.response refusal).block
    let bytes := Std.Http.Internal.Encode.encode (v := .v11) .empty response.line
    let wire := String.fromUTF8! bytes.toByteArray
    check (wire.startsWith s!"HTTP/1.1 {refusal.status} " &&
      wire.toLower.contains ("\r\n" ++ header.toLower ++ "\r\n")) s!"missing wire header {header}"

private def targets : IO Unit := do
  let (path, query) ← value (Experiments.Http.parseTarget
    "/console/v1/experiments/example/pulse_metric_result?control=baseline&test=candidate&metricID=%63onversion")
  check (path == "/console/v1/experiments/example/pulse_metric_result") "decoded request path"
  check (query == [("control", "baseline"), ("test", "candidate"), ("metricID", "conversion")])
    "decoded result query"
  for target in ["/v1/get_config?x=1&x=2", "/v1%2fget_config", "/v1/get%00config", "/v1/get_config?x=%"] do
    check (rejected (Experiments.Http.parseTarget target)) s!"reject ambiguous target {target}"

private def run : IO Unit := do
  serverOptions
  exactNumbers
  guardedJson
  specifications
  ingestion
  httpContracts
  targets
  IO.println "PASS: experiment API exact codecs and input contracts"

end Test.Experiments.Unit

def main : IO Unit := Test.Experiments.Unit.run
