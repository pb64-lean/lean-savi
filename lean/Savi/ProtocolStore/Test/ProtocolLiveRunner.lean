import Savi.ProtocolStore.Check

/-!
The live test of the protocol over PostgreSQL: given a fresh database and
the ordered migrations, replays the migrations, attaches the generated
contract and drives the moves of the protocol through
`PostgresProtocol.runMove`, one transaction each. For each design a funded
study runs from registration to a certified receipt: an offer, an
enrollment, a pause, a release, the finalization of its outcomes, the
settlement of its ready prefix, an evaluation and an inspection, with the
rows of the journal it leaves. Every refusal fails with the error
`refusal?` reads back and writes nothing to the store or to the journal;
neither does a move whose journal write fails after its store write. One
settlement admits the whole ready prefix and nothing past a gap; a veto and
an exhausted study issue no receipt. Cross-study selection of disclosed
units and requests delayed until outcomes arrive enroll no unit and reject
nothing. The database refuses updates of the journal and rows outside its
constraints, by their SQLSTATE: an allocation commitment of no stored
allocation and the removal of a committed allocation violate the foreign key
of the commitments. The predicates of a persisted journal hold on the loaded
rows and through the shipped queries, and both evaluations report the same
failing predicates on journals corrupted by rows the protocol never writes.
After a fresh connection the studies inspect as before. Every failed
assertion is printed and the process exits nonzero.
-/

namespace Savi.ProtocolStore.ProtocolLiveRunner

open Std.Async
open Savi.Protocol Savi.Store SaviDb.Queries

/-- The URL of the fresh database and the migrations, in order. -/
structure Options where
  /-- The connection URL. -/
  url : String
  /-- The migration files, in order. -/
  migrations : Array String

/-- The usage line. -/
def usage : String :=
  "usage: protocol_live_runner --url URL|- --migration PATH [--migration PATH ...]"

/-- Parses the migration arguments. -/
def parseMigrations (url : String) (paths : Array String) : List String → Except String Options
  | [] => if paths.isEmpty then .error usage else .ok { url := url, migrations := paths }
  | "--migration" :: path :: rest => parseMigrations url (paths.push path) rest
  | _ => .error usage

/-- Parses the arguments. -/
def parseOptions : List String → Except String Options
  | "--url" :: url :: rest => parseMigrations url #[] rest
  | _ => .error usage

/-! ### Fixtures -/

/-- The account the studies charge. -/
def account : AccountId := ⟨"fund"⟩

/-- An account with room for one study. -/
def tight : AccountId := ⟨"tight"⟩

/-- Enrollment data no rule excludes. -/
def plain : EnrollmentData := ⟨[]⟩

/-- Enrollment data the enrollment rule excludes. -/
def late : EnrollmentData := ⟨[("late", "yes")]⟩

/-- The authority: one raw unit of outcome is half a score, and late
enrollment data is excluded. -/
def authority : Authority Rat where
  host := {
    valuation := {
      digest := Digest.ofBytes "half".toUTF8
      value := fun x => x / 2
      excludeAtEnrollment := fun d => if d == late then some "late" else none
      excludeByBaseline := fun _ => none }
    stakeRule := none }
  noBaselineExclusions := fun _ => rfl

/-- The stored form of an outcome. -/
def codec : OutcomeCodec Rat := OutcomeCodec.rat

/-- A funded scored study that one full score rejects. -/
def spec : StudySpec where
  design := .scored
  bound := 1
  margin := 0
  alpha := 1 / 2
  minAdmitted := 1
  maxAdmitted := 10
  stakes := .constantGrid [0]
  selection := .all
  allocation := none
  exclusions := [⟨"late", .enrollment⟩]
  conditions := []
  scoreDigest := authority.host.valuation.digest
  budgetAccount := some account

/-- The study of the attacks: three full scores reject. -/
def attackSpec : StudySpec := { spec with alpha := 1 / 8, exclusions := [] }

/-- The units of an attack. -/
def indices : List Nat := [0, 1, 2]

/-- The name of a design. -/
def label : Design → String
  | .direct => "direct"
  | .scored => "scored"
  | .paired => "paired"
  | .assigned => "assigned"

/-- A unit of a section. -/
def unit (scope : String) (n : Nat) : UnitId := ⟨s!"{scope}-{n}"⟩

/-! ### The connection and the assertions -/

/-- The connection, the ticket state, the number of tickets drawn, the next
source index and the failures. -/
structure Ctx where
  /-- The checked connection. -/
  conn : Conn
  /-- The tickets: scripted values first, then a counter. -/
  tickets : IO.Ref (List Nat × Nat)
  /-- The number of tickets drawn. -/
  draws : IO.Ref Nat
  /-- The number of offers the source made. -/
  offers : IO.Ref Nat
  /-- The failed assertions. -/
  failures : IO.Ref (Array String)

/-- One draw from a ticket state. -/
def drawFrom : List Nat × Nat → Ticket × (List Nat × Nat)
  | (t :: rest, counter) => (⟨t % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, (rest, counter))
  | ([], counter) => (⟨counter % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, ([], counter + 1))

/-- The ticket source of the moves. -/
def Ctx.draw (ctx : Ctx) : Async Ticket := do
  let (t, s) := drawFrom (← ctx.tickets.get)
  ctx.tickets.set s
  ctx.draws.modify (· + 1)
  pure t

/-- Scripts the next tickets. -/
def script (ctx : Ctx) (l : List Nat) : Async Unit := ctx.tickets.modify fun p => (l, p.2)

/-- The environment of the PostgreSQL runtime, which reads the store. -/
def Ctx.env (ctx : Ctx) : Env Rat := { host := authority.host, conn := ctx.conn, draw := ctx.draw }

/-- One move of the protocol through PostgreSQL. -/
def Ctx.move (ctx : Ctx) (move : Move Rat) : Async (Except Store.Error Reply) :=
  (PostgresProtocol.runMove authority codec ctx.conn ctx.draw move).run

/-- Records a failed assertion. -/
def fail (ctx : Ctx) (message : String) : Async Unit := ctx.failures.modify (·.push message)

/-- Records `name` as failed unless `ok`. -/
def assertTrue (ctx : Ctx) (name : String) (ok : Bool) : Async Unit := unless ok do fail ctx name

/-- Records `name` as failed unless `actual` equals `expected`. -/
def assertEq {α : Type} [BEq α] [Repr α] (ctx : Ctx) (name : String) (actual expected : α) :
    Async Unit :=
  unless actual == expected do
    fail ctx s!"{name}: expected {repr expected}, got {repr actual}"

/-- Executes a statement that must succeed. -/
def exec (ctx : Ctx) (name : String) (sql : String) : Async Unit := do
  match ← (ctx.conn.withSession fun session => do pure (← session.raw.exec sql)).run with
  | .ok (.ok _) => pure ()
  | .ok (.error e) => fail ctx s!"{name}: {repr e}"
  | .error e => fail ctx s!"{name}: {repr e}"

/-- Executes a statement that must fail with the SQLSTATE. -/
def expectSqlState (ctx : Ctx) (name : String) (sql : String) (code : String) : Async Unit := do
  match ← (ctx.conn.withSession fun session => do pure (← session.raw.exec sql)).run with
  | .ok (.ok _) => fail ctx s!"{name}: the statement succeeded"
  | .ok (.error e) => assertEq ctx name e.sqlState? (some code)
  | .error e => fail ctx s!"{name}: {repr e}"

/-! ### The rows of the store and of the journal -/

/-- The tables of the store and of the journal. -/
def tables : List String :=
  ["studies", "enrollments", "scores", "admissions", "exclusions", "evaluations",
    "evaluation_components", "verdicts", "error_budgets", "error_budget_charges",
    "protocol_lock", "protocol_offers", "protocol_releases", "protocol_studies",
    "protocol_allocations", "protocol_commitments", "protocol_deliveries"]

/-- What two states of the database are compared by: the row count of each
table of the store and of the journal, as the tag of a select of its rows,
and the decoded rows of the journal. -/
structure Snapshot where
  /-- The table and the tag of the select of its rows. -/
  counts : List (String × Array String)
  /-- `protocol_offers`. -/
  offers : List (Nat × Offer)
  /-- `protocol_releases`. -/
  releases : List (Nat × UnitId)
  /-- `protocol_studies`. -/
  studies : List (StudyId × Nat × Bool)
  /-- `protocol_allocations`. -/
  allocations : List (StudyId × Nat × AllocationRecord)
  /-- `protocol_commitments`. -/
  commitments : List (Nat × StudyId × Commitment)
  /-- `protocol_deliveries`: the position, the study, the unit, the arm and
  the outcome. -/
  deliveries : List (Nat × StudyId × UnitId × Option Arm × Rat)
deriving BEq, Repr

/-- The snapshot of the database, read in one read-only transaction. -/
def snapshot (ctx : Ctx) (name : String) : Async (Option Snapshot) := do
  let loaded ← (transaction ctx.conn true fun session => do
    let mut counts := #[]
    for table in tables do
      match ← session.raw.exec s!"select 1 from savi.{table}" with
      | .ok tags => counts := counts.push (table, tags)
      | .error e => throw (.transaction "count" e)
    let rows ← loadRowsWith (PostgresProtocol.session session) codec
    pure (counts.toList, rows)).run
  match loaded with
  | .ok (counts, rows) =>
    pure (some
      { counts
        offers := rows.offers
        releases := rows.releases
        studies := rows.studies
        allocations := rows.allocations
        commitments := rows.commitments
        deliveries := rows.deliveries.map fun d =>
          (d.1, d.2.study, d.2.unit, d.2.arm, d.2.outcome) })
  | .error e =>
    fail ctx s!"{name}: reading the database failed with {repr e}"
    pure none

/-- Runs an action and asserts that it left every table of the store and of
the journal as it was. -/
def unchanged (ctx : Ctx) (name : String) (act : Async Unit) : Async Unit := do
  let before ← snapshot ctx name
  act
  let after ← snapshot ctx name
  assertTrue ctx s!"{name}: the database was read" before.isSome
  assertEq ctx s!"{name}: nothing written" after before

/-- The view of a study through the PostgreSQL runtime. -/
def view (ctx : Ctx) (name : String) (id : StudyId) : Async (Option StudyView) := do
  match ← (Runtime.read id : Postgres Rat StudyView).run ctx.env with
  | .ok v => pure (some v)
  | .error e =>
    fail ctx s!"{name}: reading the study failed with {repr e}"
    pure none

/-- The admissions of a study. -/
def admissions (ctx : Ctx) (name : String) (id : StudyId) : Async (List Admission) := do
  pure (((← view ctx name id).map (·.admissions)).getD [])

/-- The report in which every predicate holds. -/
def good : ProtocolReport :=
  ⟨true, true, true, true, true, true, true, true, true, true, true, true⟩

/-- Asserts that the predicates of the journal evaluated on the loaded rows
are the expected ones and that the shipped queries agree with them. -/
def reports (ctx : Ctx) (name : String) (expected : ProtocolReport := good) : Async Unit := do
  match ← (PostgresProtocol.checkProtocol ctx.conn codec).run,
      ← (PostgresProtocol.checkProtocolSql ctx.conn).run with
  | .ok lean, .ok sql =>
    assertEq ctx s!"{name}: report of the shipped queries" sql lean
    assertEq ctx s!"{name}: report of the loaded rows" lean expected
    assertEq ctx s!"{name}: every predicate holds" lean.all (expected == good)
  | .error e, _ => fail ctx s!"{name}: checkProtocol failed with {repr e}"
  | _, .error e => fail ctx s!"{name}: checkProtocolSql failed with {repr e}"

/-- Asserts that the predicates of the store hold on a study, on the loaded
store and through the shipped queries. -/
def storeReports (ctx : Ctx) (name : String) (id : StudyId) : Async Unit := do
  match ← (check ctx.conn id).run, ← (checkSql ctx.conn id).run with
  | .ok lean, .ok sql =>
    assertEq ctx s!"{name}: store report of the shipped queries" sql lean
    assertTrue ctx s!"{name}: every predicate of the store holds" lean.all
  | .error e, _ => fail ctx s!"{name}: check failed with {repr e}"
  | _, .error e => fail ctx s!"{name}: checkSql failed with {repr e}"

/-! ### Moves -/

/-- A move that must commit; returns its reply. -/
def step (ctx : Ctx) (name : String) (move : Move Rat) : Async (Option Reply) := do
  match ← ctx.move move with
  | .ok r => pure (some r)
  | .error e =>
    fail ctx s!"{name}: failed with {repr e}"
    pure none

/-- A move that must commit and reply `done`. -/
def done (ctx : Ctx) (name : String) (move : Move Rat) : Async Unit := do
  match ← step ctx name move with
  | some .done | none => pure ()
  | some r => fail ctx s!"{name}: replied {repr r}"

/-- A move that must fail with the refusal. -/
def refuse (ctx : Ctx) (name : String) (move : Move Rat) (reason : Refusal := .policy) :
    Async Unit := do
  match ← ctx.move move with
  | .ok r => fail ctx s!"{name}: committed with {repr r}"
  | .error e => assertEq ctx name (refusal? e) (some reason)

/-- Registers a study. -/
def register (ctx : Ctx) (name : String) (s : StudySpec) : Async (Option StudyId) := do
  match ← step ctx s!"{name}: register" (.actor (.register s)) with
  | some (.registered id) => pure (some id)
  | some r =>
    fail ctx s!"{name}: register replied {repr r}"
    pure none
  | none => pure none

/-- Offers a unit; returns its source index. -/
def offer (ctx : Ctx) (name : String) (u : UnitId) (data : EnrollmentData := plain) :
    Async (Option Nat) := do
  match ← step ctx s!"{name}: offer {u.value}" (.trusted (.offer u data)) with
  | some _ => pure (some (← ctx.offers.modifyGet fun n => (n, n + 1)))
  | none => pure none

/-- Requests the enrollment of an offered unit. -/
def request (ctx : Ctx) (name : String) (id : StudyId) (u : UnitId) (idx : Nat)
    (data : EnrollmentData := plain) : Async (Option Enrollment) := do
  match ← step ctx s!"{name}: enroll {u.value}" (.actor (.requestEnrollment id u idx data)) with
  | some (.enrolled e) => pure (some e)
  | some r =>
    fail ctx s!"{name}: enrollment of {u.value} replied {repr r}"
    pure none
  | none => pure none

/-- Offers a unit and enrolls it; returns its source index and enrollment. -/
def enroll (ctx : Ctx) (name : String) (id : StudyId) (u : UnitId)
    (data : EnrollmentData := plain) : Async (Option (Nat × Enrollment)) := do
  let some idx ← offer ctx name u data | pure none
  let some e ← request ctx name id u idx data | pure none
  pure (some (idx, e))

/-- Closes the intake of a unit. -/
def release (ctx : Ctx) (name : String) (u : UnitId) : Async Unit :=
  done ctx s!"{name}: release {u.value}" (.trusted (.release u))

/-- Finalizes an outcome. -/
def deliver (ctx : Ctx) (name : String) (id : StudyId) (u : UnitId) (value : Rat)
    (arm : Option Arm := none) : Async Unit :=
  done ctx s!"{name}: finalize {u.value}" (.trusted (.finalizeOutcome id u arm value))

/-- Settles the ready prefix of a study. -/
def settle (ctx : Ctx) (name : String) (id : StudyId) : Async Unit :=
  done ctx s!"{name}: settle" (.trusted (.settlePrefix id))

/-- Submits verdicts; returns the evaluation, the receipt and the reply. -/
def evaluate (ctx : Ctx) (name : String) (id : StudyId) (verdicts : List Verdict := []) :
    Async (Option (Evaluation × Option Receipt × Reply)) := do
  match ← step ctx s!"{name}: evaluate" (.actor (.submitVerdicts id verdicts)) with
  | some (.status key status (some ev) receipt) =>
    assertEq ctx s!"{name}: status identity" key id
    pure (some (ev, receipt, .status key status (some ev) receipt))
  | some r =>
    fail ctx s!"{name}: evaluation replied {repr r}"
    pure none
  | none => pure none

/-! ### The lifecycle of a study of each design -/

/-- A funded study of the design from registration to a certified receipt,
with the refusals on its way; returns its identity and its last status. -/
def designSection (ctx : Ctx) (design : Design) : Async (Option (StudyId × Reply)) := do
  let name := label design
  let study : StudySpec :=
    { spec with design, allocation := if design == .assigned then some (.fixed (1 / 2)) else none }
  let start ← ctx.offers.get
  let some id ← register ctx name study | pure none
  let some neighbor ← register ctx s!"{name}: neighbor" study | pure none
  let u0 := unit name 0
  let u1 := unit name 1
  done ctx s!"{name}: pause" (.actor (.pause id))
  let some idx0 ← offer ctx name u0 | pure none
  unchanged ctx s!"{name}: enrollment while paused" do
    refuse ctx s!"{name}: enrollment while paused" (.actor (.requestEnrollment id u0 idx0 plain))
  done ctx s!"{name}: continue" (.actor (.continueStudy id))
  script ctx [0]
  let some e ← request ctx name id u0 idx0 | pure none
  assertEq ctx s!"{name}: first ordinal" e.ordinal 0
  assertEq ctx s!"{name}: drawn arm" e.arm (if design == .assigned then some .candidate else none)
  let arm : Option Arm := match design with
    | .paired => some .candidate
    | .assigned => e.arm
    | .scored | .direct => none
  let value : Rat := match design with
    | .scored => 6
    | .paired => 8
    | .assigned => 2
    | .direct => 4
  unchanged ctx s!"{name}: finalization before release" do
    refuse ctx s!"{name}: finalization before release"
      (.trusted (.finalizeOutcome id u0 arm value))
  release ctx name u0
  unchanged ctx s!"{name}: second release" do release ctx name u0
  let drawn ← ctx.draws.get
  unchanged ctx s!"{name}: enrollment after release" do
    refuse ctx s!"{name}: enrollment of a released unit in another study"
      (.actor (.requestEnrollment neighbor u0 idx0 plain))
    refuse ctx s!"{name}: second enrollment of a unit"
      (.actor (.requestEnrollment id u0 idx0 plain))
  assertEq ctx s!"{name}: a refused enrollment draws no ticket" (← ctx.draws.get) drawn
  let wrong : List (Option Arm) := match design with
    | .scored | .direct => [some .candidate]
    | .paired => [none]
    | .assigned => [none, some .baseline]
  unchanged ctx s!"{name}: refused finalizations" do
    for a in wrong do
      refuse ctx s!"{name}: finalization under another arm"
        (.trusted (.finalizeOutcome id u0 a value))
    if design == .direct then
      refuse ctx s!"{name}: negative e-factor" (.trusted (.finalizeOutcome id u0 none (-1)))
        (.runtime .negativeEFactor)
  deliver ctx name id u0 value arm
  unchanged ctx s!"{name}: resent outcome" do deliver ctx name id u0 (-2) arm
  if design == .paired then
    settle ctx name id
    assertEq ctx s!"{name}: no admission before the baseline" (← admissions ctx name id) []
    deliver ctx name id u0 (-4) (some .baseline)
  settle ctx name id
  assertEq ctx s!"{name}: settled" (← admissions ctx name id) [⟨0, u0⟩]
  unchanged ctx s!"{name}: second settlement" do settle ctx name id
  let some (ev, receipt, reply) ← evaluate ctx name id | pure none
  let expected : Input := match design with
    | .scored => .scored 1
    | .paired => .paired 2
    | .assigned => .assigned .candidate (1 / 2) 1
    | .direct => .direct 2
  assertEq ctx s!"{name}: decision" ev.decision .rejectNull
  assertEq ctx s!"{name}: evidence" ev.evidence 2
  assertEq ctx s!"{name}: receipt" receipt
    (some ⟨id, specificationDigest study, ev.id, 1, digest [expected], account⟩)
  unchanged ctx s!"{name}: inspection" do
    match ← step ctx s!"{name}: inspect" (.actor (.inspect id)) with
    | some r => assertEq ctx s!"{name}: inspection replies as the evaluation" r reply
    | none => pure ()
  script ctx [0]
  let some (idx1, _) ← enroll ctx name id u1 | pure none
  release ctx name u1
  if design == .paired then
    deliver ctx name id u1 0 (some .baseline)
    deliver ctx name id u1 0 (some .candidate)
  else
    deliver ctx name id u1 0 (if design == .assigned then some .candidate else none)
  settle ctx name id
  let some (later, again, _) ← evaluate ctx s!"{name}: second" id | pure none
  assertEq ctx s!"{name}: later prefix" later.prefixLength 2
  assertEq ctx s!"{name}: the receipt names the deciding evaluation" again receipt
  let some rows ← snapshot ctx name | pure none
  let allocations := (rows.allocations.filter (·.1 == id)).map (·.2)
  assertEq ctx s!"{name}: study row" (rows.studies.filter (·.1 == id)) [(id, start, false)]
  assertEq ctx s!"{name}: allocations"
    (allocations.map fun a => (a.1, a.2.offer, a.2.sourceIdx, a.2.allocationPrefix))
    [(0, ⟨u0, plain⟩, idx0, 0), (1, ⟨u1, plain⟩, idx1, 1)]
  assertEq ctx s!"{name}: commitments" ((rows.commitments.filter (·.2.1 == id)).map (·.2.2))
    (.registration start :: allocations.map fun a => .allocation a.2)
  assertEq ctx s!"{name}: no commitment of the neighbor but its registration"
    ((rows.commitments.filter (·.2.1 == neighbor)).map (·.2.2)) [.registration start]
  let delivered : List (UnitId × Option Arm × Rat) := match design with
    | .paired =>
      [(u0, some .candidate, 8), (u0, some .baseline, -4), (u1, some .baseline, 0),
        (u1, some .candidate, 0)]
    | .assigned => [(u0, some .candidate, 2), (u1, some .candidate, 0)]
    | .scored | .direct => [(u0, none, value), (u1, none, 0)]
  assertEq ctx s!"{name}: deliveries keep the first outcome"
    ((rows.deliveries.filter (·.2.1 == id)).map (·.2.2)) delivered
  storeReports ctx name id
  reports ctx name
  match ← step ctx s!"{name}: last inspection" (.actor (.inspect id)) with
  | some status => pure (some (id, status))
  | none => pure none

/-! ### Atomic rollback -/

/-- An enrollment whose journal write fails after its store write: an
allocation the protocol never writes makes the insert of the allocation
violate the key of the unit. The move fails, the enrollment row is rolled
back with the journal, and the ticket it drew stays drawn. -/
def rollbackSection (ctx : Ctx) : Async Unit := do
  let name := "rollback"
  let some id ← register ctx name spec | pure ()
  let some decoy ← offer ctx name (unit name 0) | pure ()
  let u := unit name 1
  let some idx ← offer ctx name u | pure ()
  exec ctx "rollback: an allocation the protocol never writes"
    ("insert into savi.protocol_allocations (study_id, ordinal, unit_id, source_idx, " ++
      s!"allocation_prefix, delivery_count) values ('{id.value}', 0, '{u.value}', {decoy}, 0, 0)")
  let drawn ← ctx.draws.get
  unchanged ctx "rollback: failed journal write" do
    match ← ctx.move (.actor (.requestEnrollment id u idx plain)) with
    | .ok r => fail ctx s!"rollback: the enrollment committed with {repr r}"
    | .error (.database _) => pure ()
    | .error e => fail ctx s!"rollback: expected a failed query, got {repr e}"
  assertEq ctx "rollback: the ticket stays drawn" (← ctx.draws.get) (drawn + 1)
  assertEq ctx "rollback: no enrollment kept" ((← view ctx name id).map (·.enrollments)) (some [])
  exec ctx "rollback: remove the allocation"
    s!"delete from savi.protocol_allocations where study_id = '{id.value}'"
  let some e ← request ctx name id u idx | pure ()
  assertEq ctx "rollback: the enrollment commits on the restored journal"
    ((← view ctx name id).map (·.enrollments)) (some [e])
  reports ctx name

/-! ### Refusals -/

/-- The refusals of the protocol and of the runtime, each with nothing
written; exclusion at enrollment, selection, the pause flag and the account
bound along a study. -/
def policySection (ctx : Ctx) : Async Unit := do
  let name := "policy"
  let u (n : Nat) := unit name n
  unchanged ctx "policy: refused registrations" do
    refuse ctx "policy: unfunded registration"
      (.actor (.register { spec with budgetAccount := none }))
    refuse ctx "policy: exclusion by the baseline outcome"
      (.actor (.register { spec with exclusions := [⟨"late", .baselineOutcome⟩] }))
    refuse ctx "policy: another score digest"
      (.actor (.register { spec with scoreDigest := digest [] })) (.runtime .scoreDigestMismatch)
    refuse ctx "policy: missing stake rule"
      (.actor (.register { spec with stakes := .predictable "missing" (digest []) }))
      (.runtime .stakeRuleMismatch)
    refuse ctx "policy: unknown account"
      (.actor (.register { spec with budgetAccount := some ⟨"missing"⟩ }))
      (.runtime .unknownAccount)
  let some idx0 ← offer ctx name (u 0) | pure ()
  script ctx [0x1abcdefabcdef, 0x1abcdefabcdef, 0x1abcdefabcdef]
  let some id ← register ctx name spec | pure ()
  unchanged ctx "policy: refused requests" do
    refuse ctx "policy: unit offered before the registration"
      (.actor (.requestEnrollment id (u 0) idx0 plain))
    refuse ctx "policy: second offer of a unit" (.trusted (.offer (u 0) late))
    refuse ctx "policy: unit not offered" (.actor (.requestEnrollment id (u 1) (idx0 + 1) plain))
  let some idx1 ← offer ctx name (u 1) | pure ()
  unchanged ctx "policy: requests against the offer" do
    refuse ctx "policy: other data" (.actor (.requestEnrollment id (u 1) idx1 late))
    refuse ctx "policy: other unit" (.actor (.requestEnrollment id (u 2) idx1 plain))
  let some _ ← request ctx name id (u 1) idx1 | pure ()
  let some (_, excluded) ← enroll ctx name id (u 2) late | pure ()
  assertEq ctx "policy: excluded at enrollment"
    ((← view ctx name id).map fun v => v.exclusions.map fun x => (x.unit, x.rule))
    (some [(u 2, "late")])
  assertEq ctx "policy: excluded unit keeps its ordinal" excluded.ordinal 1
  for n in [0, 1, 2] do release ctx name (u n)
  unchanged ctx "policy: refused finalizations" do
    refuse ctx "policy: outcome of an excluded unit" (.trusted (.finalizeOutcome id (u 2) none 2))
    refuse ctx "policy: outcome of a unit not enrolled"
      (.trusted (.finalizeOutcome id (u 0) none 2))
  done ctx "policy: pause" (.actor (.pause id))
  let some idx3 ← offer ctx name (u 3) | pure ()
  refuse ctx "policy: enrollment while paused" (.actor (.requestEnrollment id (u 3) idx3 plain))
  deliver ctx name id (u 1) 1
  settle ctx name id
  assertEq ctx "policy: settlement while paused" (← admissions ctx name id) [⟨0, u 1⟩]
  done ctx "policy: continue" (.actor (.continueStudy id))
  let some _ ← request ctx name id (u 3) idx3 | pure ()
  release ctx name (u 3)
  deliver ctx name id (u 3) 0
  settle ctx name id
  assertEq ctx "policy: excluded unit skipped" (← admissions ctx name id) [⟨0, u 1⟩, ⟨1, u 3⟩]
  if let some (ev, receipt, _) ← evaluate ctx name id then
    assertEq ctx "policy: decision" ev.decision .continue
    assertEq ctx "policy: no receipt without a rejection" receipt none
  let some ratio ← register ctx "policy: ratio" { spec with selection := .ratio (1 / 2) }
    | pure ()
  script ctx [2 ^ 52]
  let some (_, unselected) ← enroll ctx name ratio (u 4) | pure ()
  release ctx name (u 4)
  assertEq ctx "policy: selection" unselected.selected false
  refuse ctx "policy: outcome of an unselected unit"
    (.trusted (.finalizeOutcome ratio (u 4) none 2))
  script ctx [0]
  let some _ ← enroll ctx name ratio (u 5) | pure ()
  release ctx name (u 5)
  deliver ctx name ratio (u 5) 2
  settle ctx name ratio
  assertEq ctx "policy: unselected unit skipped" (← admissions ctx name ratio) [⟨0, u 5⟩]
  assertEq ctx "policy: other study as it was" (← admissions ctx name id) [⟨0, u 1⟩, ⟨1, u 3⟩]
  let some _ ← register ctx "policy: tight" { spec with budgetAccount := some tight } | pure ()
  let other : StudyId := ⟨id.value.toUpper⟩
  let missing : StudyId := ⟨"00000000-0000-4000-8000-000000000000"⟩
  assertTrue ctx "policy: the other spelling differs" (other != id)
  unchanged ctx "policy: refused studies" do
    refuse ctx "policy: account bound"
      (.actor (.register { spec with budgetAccount := some tight })) (.runtime .budgetExceeded)
    refuse ctx "policy: inspection under another spelling" (.actor (.inspect other))
    refuse ctx "policy: evaluation under another spelling" (.actor (.submitVerdicts other []))
    refuse ctx "policy: settlement under another spelling" (.trusted (.settlePrefix other))
    refuse ctx "policy: inspection of no study" (.actor (.inspect missing))
      (.runtime .unknownStudy)
    refuse ctx "policy: settlement of no study" (.trusted (.settlePrefix missing))
      (.runtime .unknownStudy)
  storeReports ctx name id
  storeReports ctx "policy: ratio" ratio
  reports ctx name

/-! ### Settlement -/

/-- Settlement admits the ready prefix and no unit past a gap: the outcomes
of the later units alone lead to no admission, and once the first arrives
one settlement admits all three in enrollment order. A veto and an
exhausted study issue no receipt. -/
def prefixSection (ctx : Ctx) : Async Unit := do
  let name := "prefix"
  let u (n : Nat) := unit name n
  let some id ← register ctx name { spec with alpha := 1 / 20 } | pure ()
  for n in indices do
    let some _ ← enroll ctx name id (u n) | return
    release ctx name (u n)
  deliver ctx name id (u 1) 2
  deliver ctx name id (u 2) 2
  unchanged ctx "prefix: settlement behind a gap" do settle ctx name id
  assertEq ctx "prefix: no admission past a gap" (← admissions ctx name id) []
  deliver ctx name id (u 0) 1
  settle ctx name id
  assertEq ctx "prefix: one settlement admits the ready prefix" (← admissions ctx name id)
    (indices.map fun n => ⟨n, u n⟩)
  if let some (ev, receipt, _) ← evaluate ctx name id then
    assertEq ctx "prefix: prefix digest in enrollment order" ev.prefixDigest
      (digest [.scored (1 / 2), .scored 1, .scored 1])
    assertEq ctx "prefix: no receipt without a rejection" receipt none
  storeReports ctx name id
  for veto in [true, false] do
    let name := if veto then "veto" else "exhausted"
    let gated := { spec with maxAdmitted := 1, conditions := [⟨"gate", "required"⟩] }
    let some id ← register ctx name gated | continue
    let some _ ← enroll ctx name id (unit name 0) | continue
    release ctx name (unit name 0)
    deliver ctx name id (unit name 0) (if veto then 2 else 0)
    settle ctx name id
    let some (ev, receipt, reply) ← evaluate ctx name id [⟨"gate", !veto, digest []⟩] | continue
    assertEq ctx s!"{name}: decision" ev.decision (if veto then .vetoed ["gate"] else .exhausted)
    assertEq ctx s!"{name}: no receipt" receipt none
    match ← step ctx s!"{name}: inspect" (.actor (.inspect id)) with
    | some r => assertEq ctx s!"{name}: inspection replies as the evaluation" r reply
    | none => pure ()
    storeReports ctx name id
  reports ctx name

/-! ### Attacks -/

/-- Two studies registered at one source cursor, the first enrolling every
unit of the scope; returns them with the source index of each unit. -/
def studyPair (ctx : Ctx) (scope : String) :
    Async (Option (StudyId × StudyId × List (Nat × UnitId))) := do
  let some first ← register ctx scope attackSpec | pure none
  let some second ← register ctx s!"{scope}: second" attackSpec | pure none
  let mut offered := []
  for n in indices do
    let some (idx, _) ← enroll ctx scope first (unit scope n) | return none
    offered := offered ++ [(idx, unit scope n)]
  pure (some (first, second, offered))

/-- Cross-study selection. The actor reads the sign of each outcome of the
first study from the prefix digest of its evaluations and requests the
winners for the second: every request is refused without a ticket, the
second study enrolls no unit and rejects nothing. -/
def crossStudySection (ctx : Ctx) : Async Unit := do
  let mut attempts := 0
  let mut picked := 0
  let mut rejections := 0
  for mask in List.range 8 do
    let scope := s!"cross-{mask}"
    let some (first, second, offered) ← studyPair ctx scope | continue
    for (_, u) in offered do release ctx scope u
    let mut pre : List Input := []
    let mut wins : List (Nat × UnitId) := []
    for (n, (idx, u)) in indices.zip offered do
      deliver ctx scope first u (if mask.testBit n then 2 else -2)
      settle ctx scope first
      let some (ev, _, _) ← evaluate ctx scope first | continue
      let positive := ev.prefixDigest == digest (pre ++ [.scored 1])
      assertEq ctx s!"{scope}: sign disclosed by the first study" positive (mask.testBit n)
      if positive then wins := wins ++ [(idx, u)]
      pre := pre ++ [.scored (if positive then 1 else -1)]
    let drawn ← ctx.draws.get
    unchanged ctx s!"{scope}: requests for disclosed units" do
      for (idx, u) in wins do
        refuse ctx s!"{scope}: disclosed unit" (.actor (.requestEnrollment second u idx plain))
    attempts := attempts + wins.length
    assertEq ctx s!"{scope}: no ticket drawn for a disclosed unit" (← ctx.draws.get) drawn
    let enrolled := ((← view ctx scope second).map (·.enrollments)).getD []
    picked := picked + enrolled.length
    assertEq ctx s!"{scope}: no enrollment in the second study" enrolled []
    settle ctx scope second
    let some (ev, receipt, _) ← evaluate ctx s!"{scope}: second" second | continue
    assertEq ctx s!"{scope}: empty second study" ev.prefixLength 0
    assertEq ctx s!"{scope}: no receipt" receipt none
    if ev.decision == .rejectNull then rejections := rejections + 1
  assertEq ctx "cross-study: every disclosed winner requested" attempts 12
  assertEq ctx "cross-study: enrollments" picked 0
  assertEq ctx "cross-study: rejections" rejections 0

/-- The same request for every unit, in every history. -/
def requestAll (ctx : Ctx) (scope : String) (second : StudyId) (offered : List (Nat × UnitId)) :
    Async (List UnitId × Nat) := do
  let mut accepted := []
  let mut denied := 0
  for (idx, u) in offered do
    match ← ctx.move (.actor (.requestEnrollment second u idx plain)) with
    | .ok (.enrolled _) => accepted := accepted ++ [u]
    | .ok r => fail ctx s!"{scope}: request replied {repr r}"
    | .error e =>
      if refusal? e == some .policy then denied := denied + 1
      else fail ctx s!"{scope}: request failed with {repr e}"
  pure (accepted, denied)

/-- Outcome-dependent latency. The losses of the first study arrive before
the requests for the second and its wins after them: with intake closed
every request is refused and nothing is rejected. The control makes the
same requests during intake, shares the roster and rejects exactly on three
wins. -/
def delayedSection (ctx : Ctx) : Async Unit := do
  let mut accepted := 0
  let mut denied := 0
  let mut rejections := 0
  let mut honest := 0
  for mask in List.range 8 do
    let scope := s!"delayed-{mask}"
    if let some (first, second, offered) ← studyPair ctx scope then
      for (_, u) in offered do release ctx scope u
      for (n, (_, u)) in indices.zip offered do
        unless mask.testBit n do deliver ctx scope first u (-2)
      let (enrolled, refusals) ← requestAll ctx scope second offered
      accepted := accepted + enrolled.length
      denied := denied + refusals
      for (n, (_, u)) in indices.zip offered do
        if mask.testBit n then
          deliver ctx scope first u 2
          if enrolled.contains u then deliver ctx scope second u 2
      settle ctx scope first
      settle ctx scope second
      if let some (ev, receipt, _) ← evaluate ctx scope second then
        assertEq ctx s!"{scope}: receipt exactly on a rejection" receipt.isSome
          (ev.decision == .rejectNull)
        if ev.decision == .rejectNull then rejections := rejections + 1
    let scope := s!"shared-{mask}"
    if let some (first, second, offered) ← studyPair ctx scope then
      let requests ← requestAll ctx scope second offered
      assertEq ctx s!"{scope}: prospective sharing" requests (offered.map (·.2), 0)
      for (_, u) in offered do release ctx scope u
      for (n, (_, u)) in indices.zip offered do
        let value : Rat := if mask.testBit n then 2 else -2
        deliver ctx scope first u value
        deliver ctx scope second u value
      settle ctx scope first
      settle ctx scope second
      assertEq ctx s!"{scope}: shared roster" (← admissions ctx scope second)
        ((indices.zip offered).map fun (n, (_, u)) => ⟨n, u⟩)
      if let some (ev, receipt, _) ← evaluate ctx scope second then
        let reject := indices.all mask.testBit
        assertEq ctx s!"{scope}: decision" (ev.decision == .rejectNull) reject
        assertEq ctx s!"{scope}: funded receipt" receipt.isSome reject
        if receipt.isSome then honest := honest + 1
  assertEq ctx "delayed: enrollments" accepted 0
  assertEq ctx "delayed: refusals" denied 24
  assertEq ctx "delayed: rejections" rejections 0
  assertEq ctx "delayed: rejections of the shared roster" honest 1

/-! ### The rules the database enforces -/

/-- The journal rows of one study the raw statements address. -/
structure Target where
  /-- The study. -/
  id : StudyId
  /-- Its source cursor. -/
  start : Nat
  /-- A unit enrolled in it and released, with a finalized outcome. -/
  enrolled : UnitId
  /-- The source index of that unit. -/
  enrolledIdx : Nat
  /-- A unit enrolled in it whose intake is open. -/
  intake : UnitId
  /-- A unit offered after them and released, enrolled in no study. -/
  free : UnitId
  /-- The source index of that unit. -/
  freeIdx : Nat

/-- A study with an enrolled, released and finalized unit, a unit in intake
and a released unit no study enrolled. -/
def target (ctx : Ctx) : Async (Option Target) := do
  let name := "target"
  let start ← ctx.offers.get
  let some id ← register ctx name spec | pure none
  let some (enrolledIdx, _) ← enroll ctx name id (unit name 0) | pure none
  release ctx name (unit name 0)
  deliver ctx name id (unit name 0) 2
  let some _ ← enroll ctx name id (unit name 1) | pure none
  let some freeIdx ← offer ctx name (unit name 2) | pure none
  release ctx name (unit name 2)
  pure (some ⟨id, start, unit name 0, enrolledIdx, unit name 1, unit name 2, freeIdx⟩)

/-- The bytes of the rational one in the codec, as a literal. -/
def one : String := "convert_to('[1,1]', 'UTF8')"

/-- The journal is appended and never updated, a study keeps its identity
and its source cursor, and each table refuses rows outside its keys and
checks; the pause flag alone moves. An allocation commitment names a stored
allocation of its study: one of a study without allocations, one at an
ordinal its study does not store and the removal of a committed allocation
are refused, and the journal reads back as before. -/
def databaseSection (ctx : Ctx) (t : Target) : Async Unit := do
  let id := t.id.value
  let some bare ← register ctx "database: bare" spec | pure ()
  unchanged ctx "database: refused statements" do
    for (table, column) in [("protocol_lock", "id"), ("protocol_offers", "data"),
        ("protocol_releases", "unit_id"), ("protocol_allocations", "delivery_count"),
        ("protocol_commitments", "kind"), ("protocol_deliveries", "outcome")] do
      expectSqlState ctx s!"database: update of {table}"
        s!"update savi.{table} set {column} = {column}" "23000"
    expectSqlState ctx "database: update of a source cursor"
      s!"update savi.protocol_studies set source_start = source_start + 1 where study_id = '{id}'"
      "23000"
    expectSqlState ctx "database: update of a study identity"
      ("update savi.protocol_studies set study_id = '00000000-0000-4000-8000-000000000000' " ++
        s!"where study_id = '{id}'")
      "23000"
    expectSqlState ctx "database: second lock row"
      "insert into savi.protocol_lock (id) values (2)" "23514"
    expectSqlState ctx "database: lock row again"
      "insert into savi.protocol_lock (id) values (1)" "23505"
    expectSqlState ctx "database: negative source index"
      "insert into savi.protocol_offers (source_idx, unit_id, data) values (-1, 'negative', '[]')"
      "23514"
    expectSqlState ctx "database: second offer of a unit"
      ("insert into savi.protocol_offers (source_idx, unit_id, data) " ++
        s!"values (1000000, '{t.enrolled.value}', '[]')")
      "23505"
    expectSqlState ctx "database: second release of a unit"
      s!"insert into savi.protocol_releases (seq, unit_id) values (1000000, '{t.enrolled.value}')"
      "23505"
    expectSqlState ctx "database: negative release position"
      "insert into savi.protocol_releases (seq, unit_id) values (-1, 'negative')" "23514"
    expectSqlState ctx "database: protocol row of no study"
      ("insert into savi.protocol_studies (study_id, source_start, paused) " ++
        "values ('00000000-0000-4000-8000-000000000000', 0, false)")
      "23503"
    expectSqlState ctx "database: negative source cursor"
      ("insert into savi.protocol_studies (study_id, source_start, paused) " ++
        s!"values ('{id}', -1, false)")
      "23514"
    let allocation (ordinal : Nat) (u : String) (idx : Nat) :=
      "insert into savi.protocol_allocations (study_id, ordinal, unit_id, source_idx, " ++
        s!"allocation_prefix, delivery_count) values ('{id}', {ordinal}, '{u}', {idx}, 0, 0)"
    expectSqlState ctx "database: allocation of no offer"
      (allocation 1000000 "nobody" 1000000) "23503"
    expectSqlState ctx "database: second allocation of a unit"
      (allocation 1000000 t.enrolled.value t.enrolledIdx) "23505"
    expectSqlState ctx "database: second allocation at an ordinal"
      (allocation 0 t.free.value t.freeIdx) "23505"
    let commitment (kind start ordinal : String) :=
      "insert into savi.protocol_commitments (seq, study_id, kind, source_start, " ++
        s!"allocation_ordinal) values (1000000, '{id}', '{kind}', {start}, {ordinal})"
    expectSqlState ctx "database: commitment of another kind" (commitment "other" "0" "null")
      "23514"
    expectSqlState ctx "database: registration without a cursor"
      (commitment "registration" "null" "null") "23514"
    expectSqlState ctx "database: registration with an ordinal"
      (commitment "registration" "0" "0") "23514"
    expectSqlState ctx "database: allocation without an ordinal"
      (commitment "allocation" "null" "null") "23514"
    expectSqlState ctx "database: allocation with a cursor" (commitment "allocation" "0" "0")
      "23514"
    expectSqlState ctx "database: second commitment at a position"
      ("insert into savi.protocol_commitments (seq, study_id, kind, source_start, " ++
        s!"allocation_ordinal) values (0, '{id}', 'registration', 0, null)")
      "23505"
    expectSqlState ctx "database: allocation commitment of a study without allocations"
      ("insert into savi.protocol_commitments (seq, study_id, kind, source_start, " ++
        s!"allocation_ordinal) values (1000000, '{bare.value}', 'allocation', null, 0)")
      "23503"
    expectSqlState ctx "database: allocation commitment at an ordinal not stored"
      (commitment "allocation" "null" "1000000") "23503"
    expectSqlState ctx "database: removal of a committed allocation"
      s!"delete from savi.protocol_allocations where study_id = '{id}' and ordinal = 0" "23503"
    expectSqlState ctx "database: second outcome of a unit"
      ("insert into savi.protocol_deliveries (seq, study_id, unit_id, arm, outcome) " ++
        s!"values (1000000, '{id}', '{t.enrolled.value}', null, {one})")
      "23505"
    expectSqlState ctx "database: outcome of no study"
      ("insert into savi.protocol_deliveries (seq, study_id, unit_id, arm, outcome) " ++
        s!"values (1000000, '00000000-0000-4000-8000-000000000000', 'nobody', null, {one})")
      "23503"
  let paused (flag : Bool) :=
    s!"update savi.protocol_studies set paused = {flag} where study_id = '{id}'"
  exec ctx "database: the pause flag moves" (paused true)
  let flag := (← snapshot ctx "database").map fun s =>
    (s.studies.filter (·.1 == t.id)).map (·.2.2)
  assertEq ctx "database: the pause flag is stored" flag (some [true])
  exec ctx "database: the pause flag moves back" (paused false)
  reports ctx "database"

/-! ### Corrupted journals -/

/-- Inserts rows the protocol never writes, asserts the report of the loaded
rows and that the shipped queries agree with it, and removes the rows. -/
def corrupted (ctx : Ctx) (name : String) (insert remove : String) (expected : ProtocolReport) :
    Async Unit := do
  exec ctx s!"corrupt: {name}" insert
  reports ctx s!"corrupt: {name}" expected
  exec ctx s!"corrupt: {name}: restore" remove

/-- Each predicate fails on a journal corrupted against it, on the loaded
rows and through the shipped queries alike, and holds again on the restored
journal. -/
def corruptionSection (ctx : Ctx) (t : Target) : Async Unit := do
  reports ctx "corrupt: before"
  let some rows ← snapshot ctx "corrupt" | pure ()
  let some (first, early) := rows.offers.head? | fail ctx "corrupt: no offer"
  assertTrue ctx "corrupt: an offer before the source cursor" (first < t.start)
  let id := t.id.value
  let ordinal := (rows.allocations.filter (·.1 == t.id)).length
  let seq := rows.commitments.length
  let position := rows.deliveries.length
  corrupted ctx "offer beyond the next source index"
    "insert into savi.protocol_offers (source_idx, unit_id, data) values (1000000, 'gap', '[]')"
    "delete from savi.protocol_offers where source_idx = 1000000"
    { good with offersDense := false }
  corrupted ctx "release beyond the next position"
    "insert into savi.protocol_releases (seq, unit_id) values (1000000, 'gap')"
    "delete from savi.protocol_releases where seq = 1000000"
    { good with releasesDense := false }
  let commitment (seq : Nat) (kind start ordinal : String) :=
    "insert into savi.protocol_commitments (seq, study_id, kind, source_start, " ++
      s!"allocation_ordinal) values ({seq}, '{id}', '{kind}', {start}, {ordinal})"
  let uncommit (seq : Nat) := s!"delete from savi.protocol_commitments where seq = {seq}"
  corrupted ctx "commitment beyond the next position"
    (commitment 1000000 "registration" (toString t.start) "null") (uncommit 1000000)
    { good with commitmentsDense := false, commitmentsIndexed := false, studiesIndexed := false }
  corrupted ctx "second registration of a study"
    (commitment seq "registration" (toString t.start) "null") (uncommit seq)
    { good with commitmentsIndexed := false, studiesIndexed := false }
  corrupted ctx "second commitment of an allocation"
    (commitment seq "allocation" "null" "0") (uncommit seq)
    { good with commitmentsIndexed := false, studiesIndexed := false }
  let delivery (seq : Nat) (u arm : String) :=
    "insert into savi.protocol_deliveries (seq, study_id, unit_id, arm, outcome) " ++
      s!"values ({seq}, '{id}', '{u}', {arm}, {one})"
  let undeliver (seq : Nat) := s!"delete from savi.protocol_deliveries where seq = {seq}"
  corrupted ctx "delivery beyond the next position"
    (delivery 1000000 t.enrolled.value "'baseline'") (undeliver 1000000)
    { good with deliveriesDense := false }
  corrupted ctx "delivery of a unit in intake"
    (delivery position t.intake.value "null") (undeliver position)
    { good with deliveriesReleased := false }
  corrupted ctx "delivery of a unit not enrolled"
    (delivery position t.free.value "null") (undeliver position)
    { good with deliveriesEnrolled := false }
  let allocation (ordinal : Nat) (u : String) (idx : Nat) :=
    "insert into savi.protocol_allocations (study_id, ordinal, unit_id, source_idx, " ++
      s!"allocation_prefix, delivery_count) values ('{id}', {ordinal}, '{u}', {idx}, 0, 0)"
  let unallocate (ordinal : Nat) :=
    s!"delete from savi.protocol_allocations where study_id = '{id}' and ordinal = {ordinal}"
  corrupted ctx "allocation beyond the next ordinal"
    (allocation 1000000 t.free.value t.freeIdx) (unallocate 1000000)
    { good with allocationsDense := false, allocationsEnrolled := false, studiesIndexed := false }
  corrupted ctx "allocation without an enrollment"
    (allocation ordinal t.free.value t.freeIdx) (unallocate ordinal)
    { good with allocationsEnrolled := false, studiesIndexed := false }
  corrupted ctx "committed allocation without an enrollment"
    (allocation ordinal t.free.value t.freeIdx ++ "; " ++
      commitment seq "allocation" "null" (toString ordinal))
    (uncommit seq ++ "; " ++ unallocate ordinal)
    { good with allocationsEnrolled := false }
  corrupted ctx "allocation of another unit's offer"
    (allocation ordinal "ghost" t.freeIdx) (unallocate ordinal)
    { good with allocationsOffered := false, allocationsEnrolled := false,
                studiesIndexed := false }
  corrupted ctx "allocation before the source cursor"
    (allocation ordinal early.unit.value first) (unallocate ordinal)
    { good with allocationsOffered := false, allocationsEnrolled := false,
                studiesIndexed := false }
  match ← (Runtime.register { spec with budgetAccount := none } : Postgres Rat StudyId).run
      ctx.env with
  | .ok outside =>
    reports ctx "corrupt: study registered outside the protocol"
      { good with studiesRegistered := false }
    exec ctx "corrupt: study registered outside the protocol: restore"
      s!"delete from savi.studies where id = '{outside.value}'"
  | .error e => fail ctx s!"corrupt: registration outside the protocol failed with {repr e}"
  reports ctx "corrupt: restored"
  assertEq ctx "corrupt: the journal is restored" (← snapshot ctx "corrupt") (some rows)

/-! ### A fresh connection -/

/-- After a fresh connection each study inspects as before, and the
database holds the rows it held. -/
def freshSection (ctx : Ctx) (studies : List (StudyId × Reply)) (before : Option Snapshot) :
    Async Unit := do
  assertTrue ctx "fresh: studies to inspect" (studies.length == 4)
  for (id, status) in studies do
    match ← step ctx "fresh: inspect" (.actor (.inspect id)) with
    | some r => assertEq ctx "fresh: inspection replies as before" r status
    | none => pure ()
    match status with
    | .status _ _ _ (some _) => pure ()
    | r => fail ctx s!"fresh: no receipt in {repr r}"
  assertTrue ctx "fresh: the database was read" before.isSome
  assertEq ctx "fresh: the rows are those before" (← snapshot ctx "fresh") before
  reports ctx "fresh"

/-- Connects, replays the migrations and attaches. -/
def connect (config : Pg.ConnectConfig) (migrations : Array String) : Async Conn := do
  let raw ← Pg.connect config
  for path in migrations do
    let sql ← IO.FS.readFile path
    match ← raw.exec sql with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"migration {path}: {repr e}")
  match ← (attach raw).run with
  | .ok conn => pure conn
  | .error e => throw (IO.userError s!"attach: {repr e}")

/-- The whole test. -/
def run (options : Options) : Async UInt32 := do
  let url ← if options.url == "-" then do
    pure (← (← IO.getStdin).getLine).trimAsciiEnd.toString
  else pure options.url
  let config ← match Pg.ConnectConfig.parseUri url with
    | .ok c => pure c
    | .error _ => throw (IO.userError "invalid PostgreSQL URL")
  let failures ← IO.mkRef (#[] : Array String)
  let tickets ← IO.mkRef (([] : List Nat), 1)
  let draws ← IO.mkRef 0
  let offers ← IO.mkRef 0
  let ctx : Ctx := ⟨← connect config options.migrations, tickets, draws, offers, failures⟩
  for budget in [(⟨account, 1000⟩ : ErrorBudget), ⟨tight, 1 / 2⟩] do
    match ← (createBudget ctx.conn budget).run with
    | .ok () => pure ()
    | .error e => fail ctx s!"creating the account {budget.id.value} failed with {repr e}"
  reports ctx "empty journal"
  let mut studies := []
  for design in [Design.scored, .paired, .assigned, .direct] do
    if let some study ← designSection ctx design then studies := studies ++ [study]
  rollbackSection ctx
  policySection ctx
  prefixSection ctx
  crossStudySection ctx
  delayedSection ctx
  if let some t ← target ctx then
    databaseSection ctx t
    corruptionSection ctx t
  reports ctx "before the fresh connection"
  let before ← snapshot ctx "before the fresh connection"
  assertEq ctx "offers stored" (before.map (·.offers.length)) (some (← offers.get))
  ctx.conn.close
  let ctx : Ctx := ⟨← connect config #[], tickets, draws, offers, failures⟩
  freshSection ctx studies before
  ctx.conn.close
  let fs ← failures.get
  if fs.isEmpty then
    IO.println "PASS lean-savi protocol live test"
    pure 0
  else
    for f in fs do
      IO.eprintln s!"FAIL {f}"
    pure 1

/-- Parses the arguments and runs the test. -/
def main (args : List String) : IO UInt32 :=
  Async.block do
    match parseOptions args with
    | .error e =>
      IO.eprintln e
      pure 2
    | .ok options =>
      try run options
      catch e =>
        IO.eprintln s!"FAIL lean-savi protocol live test: {e}"
        pure 1

end Savi.ProtocolStore.ProtocolLiveRunner

def main (args : List String) : IO UInt32 := Savi.ProtocolStore.ProtocolLiveRunner.main args
