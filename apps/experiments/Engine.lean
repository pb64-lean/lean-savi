import experiments.Model
import experiments.Sql
import Savi.Store.Check

/-!
The durable application adapter. Each write owns one database transaction;
SAVI remains responsible for study transitions, evidence and decisions.
The catalog is separate from the mathematical library's persistence schema.
-/

namespace Experiments

open Lean (Json)
open Savi
open Std.Async

structure Backend where
  conn : Savi.Store.Conn
  draw : Async Ticket

def randomTicket : Async Ticket := do
  let bytes ← IO.getRandomBytes 8
  let n := bytes.data.foldl (fun n b => n * 256 + b.toNat) 0
  pure ⟨n % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

def identity (backend : Backend) : Async String := do
  pure (uuidOfTickets (← backend.draw) (← backend.draw) (← backend.draw))

def migrateCatalog (raw : Pg.Connection) : Async (Except String Unit) := do
  match ← raw.exec Sql.migration with
  | .ok _ => pure (.ok ())
  | .error _ => pure (.error "experiment catalog migration failed")

/-- Attaches an existing schema; migrations are an explicit startup operation. -/
def «initialize» (raw : Pg.Connection) : Async (Except String Backend) := do
  match ← (Savi.Store.attach raw).run with
  | .error _ => pure (.error "SAVI database schema attachment failed")
  | .ok conn =>
    let probe ← (conn.withSession fun session => do
      match ← session.raw.query "select name from savi_experiments.catalog limit 0" with
      | .ok _ => pure ()
      | .error e => throw (Savi.Store.Error.transaction "catalog" e)).run
    match probe with
    | .error _ =>
      pure (.error "experiment catalog is unavailable; apply migrations first")
    | .ok _ => pure (.ok ⟨conn, randomTicket⟩)

private def openConnected (raw : Pg.Connection) (draw : Async Ticket) :
    Async (Except String Backend) := do
  let result ← try Experiments.initialize raw catch _err =>
    pure (.error "database initialization failed")
  match result with
  | .error e =>
    raw.close
    pure (.error e)
  | .ok b => pure (.ok { b with draw := draw })

def Backend.open (url : String) (draw : Async Ticket) : Async (Except String Backend) := do
  try
    openConnected (← Pg.connectUri url) draw
  catch _err => pure (.error "database connection failed")

def Backend.close (backend : Backend) : Async Unit := backend.conn.close

private def query (session : Savi.Store.Session) (sql : String)
    (params : Array String := #[]) : Savi.Store.DbM Pg.Rows := do
  match ← session.raw.prepare "" sql with
  | .error e => throw (Savi.Store.Error.transaction "catalog prepare" e)
  | .ok _ =>
    match ← session.raw.execute "" (params.map fun s => some s.toUTF8) with
    | .ok rows => pure rows
    | .error e => throw (Savi.Store.Error.transaction "catalog query" e)

private def catalog (session : Savi.Store.Session) (sql key : String) :
    Savi.Store.DbM (Option Catalog) := do
  let rows ← query session sql #[key]
  if rows.rows.isEmpty then return none
  let parsed := do
    let text ← rows.get (α := String) 0 0
    parseCatalog (← Json.parse text)
  match parsed with
  | .ok c => pure (some c)
  | .error _ => throw (Savi.Store.Error.corrupt "savi_experiments.catalog" "row" "invalid catalog")

private def transition {α : Type} (x : Except Savi.Error α) : Savi.Store.DbM α :=
  match x with
  | .ok a => pure a
  | .error e => throw (Savi.Store.Error.refused e)

private def databaseReply (e : Savi.Store.Error) : Reply :=
  match e with
  | .refused .unknownStudy => failure 404 "not_found" "experiment not found"
  | .refused .notEnrolled => failure 409 "not_enrolled" "obtain an assignment before recording an outcome"
  | .refused (.invalidSpecification reason) => failure 400 "invalid_specification" reason
  | .refused _ => failure 409 "transition_refused" "the study transition was refused"
  | _ => failure 503 "database_unavailable" "the database operation could not be completed"

private def run (x : Savi.Store.DbM Reply) : Async Reply := do
  match ← x.run with
  | .ok r => pure r
  | .error e => pure (databaseReply e)

private def lockedStore (session : Savi.Store.Session) (id : StudyId) : Savi.Store.DbM Store := do
  let _ ← Savi.Store.DbM.query (SaviDb.Queries.LockStudy.run session { id := id.value })
  Savi.Store.load session id

private def assignmentJson (c : Catalog) (e : Enrollment) : Json :=
  let arm := e.arm.getD .baseline
  Json.mkObj [("name", .str c.name),
    ("value", if arm = .baseline then c.baseline else c.candidate),
    ("group_name", .str (armName arm)), ("rule_id", .str (armName arm)),
    ("savi", Json.mkObj [("experimentID", .str c.id.value),
      ("propensity", rationalJson (e.propensity.getD (1 / 2)))])]

private def evaluationJson (c : Catalog) (s : Study) (st : Store) (e : Evaluation) : Json :=
  let terminal := match s.terminalEvaluation.bind st.evaluation with
    | none => Json.null
    | some t => Json.mkObj [("id", .str t.id.value), ("prefixLength", naturalJson t.prefixLength),
        ("evidence", rationalJson t.evidence), ("decision", .str (decisionName t.decision))]
  Json.mkObj [("id", .str c.id.value), ("name", .str c.name), ("metricName", .str c.metricName),
    ("methodology", .str "savi"), ("enrolled", naturalJson (st.enrollments c.id).length),
    ("admitted", naturalJson (st.admissions c.id).length),
    ("pending", naturalJson ((st.enrollments c.id).length - (st.admissions c.id).length)),
    ("prefixLength", naturalJson e.prefixLength), ("evidence", rationalJson e.evidence),
    ("threshold", rationalJson (1 / s.specification.alpha)),
    ("alpha", rationalJson s.specification.alpha),
    ("decision", .str (decisionName e.decision)),
    ("components", .arr ((e.components.map rationalJson).toArray)),
    ("terminalEvaluation", terminal), ("specificationDigest", .str s.specificationDigest.toHex),
    ("prefixDigest", .str e.prefixDigest.toHex), ("runtimeDigest", .str e.runtimeDigest.toHex)]

def create (backend : Backend) (request : Create) : Async Reply := run <|
  Savi.Store.transaction backend.conn false fun session => do
    let _ ← query session Sql.lockName #[request.name]
    if let some c ← catalog session Sql.byName request.name then
      let st ← Savi.Store.load session c.id
      let some s := st.study c.id | return failure 503 "invalid_catalog" "experiment state is unavailable"
      if s.specification = request.spec && c.metricName = request.metricName &&
          jsonEquivalent c.baseline request.baseline && jsonEquivalent c.candidate request.candidate then
        return ok (Json.mkObj [("data", catalogJson c)])
      return failure 409 "experiment_exists" "an experiment with that name has a different definition"
    let id : StudyId := ⟨← identity backend⟩
    let before := Store.initial []
    let after ← transition (before.register host id request.spec)
    Savi.Store.write session (Savi.Store.appended before after)
    let c : Catalog := ⟨id, request.name, request.metricName,
      normalizeJson request.baseline, normalizeJson request.candidate⟩
    let _ ← query session Sql.insert #[c.name, id.value, c.metricName,
      c.baseline.compress, c.candidate.compress]
    pure ⟨201, Json.mkObj [("data", catalogJson c)]⟩

def getConfig (backend : Backend) (name : String) (unit : UnitId) : Async Reply := run <|
  Savi.Store.transaction backend.conn false fun session => do
    let some c ← catalog session Sql.byName name | return failure 404 "not_found" "experiment not found"
    let before ← lockedStore session c.id
    if let some e := before.enrollment c.id unit then return ok (assignmentJson c e)
    let some s := before.study c.id | return failure 404 "not_found" "experiment not found"
    if s.status = .terminal then
      return failure 409 "experiment_terminal" "the experiment has stopped assigning new units"
    if (before.enrollments c.id).length ≥ s.specification.maxAdmitted then
      return failure 409 "enrollment_limit" "the experiment has reached its enrollment limit"
    let ticket ← backend.draw
    let (e, after) ← transition (before.enroll host c.id unit ⟨[]⟩ ticket)
    Savi.Store.write session (Savi.Store.appended before after)
    pure (ok (assignmentJson c e))

private def drain (backend : Backend) (c : Catalog) (st : Store) : Savi.Store.DbM Store := do
  let mut current := st
  let enrollments := (st.enrollments c.id).mergeSort fun a b => a.ordinal ≤ b.ordinal
  for enrollment in enrollments do
    if current.admitted c.id enrollment.unit then continue
    if (current.scores c.id enrollment.unit).isEmpty then break
    let (_, admitted) ← transition (current.admit host c.id enrollment.unit)
    let evalId : EvaluationId := ⟨← identity backend⟩
    let (_, evaluated) ← transition (admitted.evaluate host c.id [] evalId)
    current := evaluated
  pure current

def logEvents (backend : Backend) (events : List Event) : Async Reply := run <|
  Savi.Store.transaction backend.conn false fun session => do
    let first :: _ := events | return failure 400 "invalid_events" "events must not be empty"
    let some c ← catalog session Sql.byName first.configName |
      return failure 404 "not_found" "experiment not found"
    let before ← lockedStore session c.id
    let some s := before.study c.id | return failure 404 "not_found" "experiment not found"
    let mut after := before
    let mut duplicates := 0
    for event in events do
      if event.configName ≠ c.name || event.metricName ≠ c.metricName then
        return failure 400 "metric_mismatch" "every event must name the registered experiment and metric"
      if event.value.abs > s.specification.bound then
        return failure 400 "outcome_out_of_bounds" "finalized outcome exceeds the registered score bound"
      if (after.enrollment c.id event.unit).isNone then
        return failure 409 "not_enrolled" "obtain an assignment before recording an outcome"
      match (after.scores c.id event.unit).head? with
      | some previous =>
        if previous.value ≠ event.value then
          return failure 409 "outcome_conflict" "the unit already has a different finalized outcome"
        duplicates := duplicates + 1
      | none => after ← transition (after.score host c.id event.unit none event.value)
    after ← drain backend c after
    let evalId : EvaluationId := ⟨← identity backend⟩
    let evaluation ← transition (after.resume host c.id evalId)
    Savi.Store.write session (Savi.Store.appended before after)
    pure (ok (Json.mkObj [("success", .bool true), ("data", Json.mkObj
      [("received", naturalJson events.length), ("duplicates", naturalJson duplicates),
       ("admitted", naturalJson (after.admissions c.id).length),
       ("pending", naturalJson ((after.enrollments c.id).length - (after.admissions c.id).length)),
       ("decision", .str (decisionName evaluation.decision)),
       ("evidence", rationalJson evaluation.evidence)])]))

private def validUuid (id : String) : Bool :=
  let groups := id.splitOn "-"
  groups.map String.length == [8, 4, 4, 4, 12] && groups.all fun group => group.all Char.isHexDigit

def results (backend : Backend) (id : String) (metric : String) : Async Reply := do
  unless validUuid id do return failure 404 "not_found" "experiment not found"
  run <| Savi.Store.transaction backend.conn true fun session => do
    let some c ← catalog session Sql.byId id | return failure 404 "not_found" "experiment not found"
    if metric ≠ c.metricName then return failure 400 "metric_mismatch" "metricID must match the registered metricName"
    let st ← Savi.Store.load session c.id
    let some s := st.study c.id | return failure 404 "not_found" "experiment not found"
    let evalId : EvaluationId := ⟨← identity backend⟩
    let e ← transition (st.resume host c.id evalId)
    pure (ok (Json.mkObj [("data", evaluationJson c s st e)]))

private def parseQuery (query : List (String × String)) : Except String String := do
  let names := query.map Prod.fst
  unless names.length = names.eraseDups.length do throw "duplicate query parameters are not supported"
  for name in names do
    unless ["control", "test", "metricID"].contains name do throw s!"unsupported query parameter: {name}"
  let get (name : String) := ((query.find? fun p => p.1 == name).map Prod.snd).getD ""
  unless get "control" = "baseline" && get "test" = "candidate" do
    throw "control=baseline and test=candidate are required"
  checkedName (get "metricID")

def handle (backend : Backend) (method path : String) (query : List (String × String))
    (body : Json) : Async Reply := do
  let postRoute := ["/console/v1/experiments", "/v1/get_config", "/v1/log_event"].contains path
  let resultRoute := match path.splitOn "/" with
    | ["", "console", "v1", "experiments", _, "pulse_metric_result"] => true
    | _ => false
  if (postRoute && method ≠ "POST") || (resultRoute && method ≠ "GET") then
    return failure 405 "method_not_allowed" "the HTTP method is not supported for this endpoint"
  if method = "POST" && !query.isEmpty then
    return failure 400 "invalid_query" "POST endpoints do not accept query parameters"
  if method = "POST" && path = "/console/v1/experiments" then
    match parseCreate body with
    | .error e => return failure 400 "invalid_request" e
    | .ok request => return ← create backend request
  if method = "POST" && path = "/v1/get_config" then
    match parseConfig body with
    | .error e => return failure 400 "invalid_request" e
    | .ok (name, unit) => return ← getConfig backend name unit
  if method = "POST" && path = "/v1/log_event" then
    match parseEvents body with
    | .error e => return failure 400 "invalid_request" e
    | .ok events => return ← logEvents backend events
  if method = "GET" then
    match path.splitOn "/" with
    | ["", "console", "v1", "experiments", id, "pulse_metric_result"] =>
      match parseQuery query with
      | .error e => return failure 400 "invalid_query" e
      | .ok metric => return ← results backend id metric
    | _ => pure ()
  pure (failure 404 "not_found" "endpoint not found")

end Experiments
