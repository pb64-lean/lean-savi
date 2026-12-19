import Savi.Store.Check
import Test.Scripts

/-!
The live test of the PostgreSQL store: given a fresh database and the
ordered migrations, replays the migrations, attaches the generated contract
and drives the runtime end to end for each design through the PostgreSQL
store and, from the same tickets, through the in-memory runtime, asserting
the same results on exact rationals; that the report of the loaded store
equals the in-memory report, that the shipped queries agree with it and that
every predicate holds; every refusal, with nothing written; the resumption
after a fresh connection; the rules the database enforces, by their
SQLSTATE; and, on stores corrupted by rows the runtime never writes, that the
shipped queries agree with the predicates and that the corrupted predicate
fails. A study with three conditions evaluated with verdicts submitted out
of name order holds the evaluation `evaluate` returns to the row `read` and
`resume` yield. Every failed assertion is printed and the process exits
nonzero.
-/

namespace Savi.Store.LiveRunner

open Std.Async
open SaviDb.Queries

/-- The URL of the fresh database and the migrations, in order. -/
structure Options where
  /-- The connection URL. -/
  url : String
  /-- The migration files, in order. -/
  migrations : Array String

/-- The usage line. -/
def usage : String := "usage: live_runner --url URL|- --migration PATH [--migration PATH ...]"

/-- Parses the migration arguments. -/
def parseMigrations (url : String) (paths : Array String) : List String → Except String Options
  | [] => if paths.isEmpty then .error usage else .ok { url := url, migrations := paths }
  | "--migration" :: path :: rest => parseMigrations url (paths.push path) rest
  | _ => .error usage

/-- Parses the arguments. -/
def parseOptions : List String → Except String Options
  | "--url" :: url :: rest => parseMigrations url #[] rest
  | _ => .error usage

/-- The ticket source of the in-memory runtime: scripted values first, then
a counter. -/
abbrev Tickets := StateM (List Nat × Nat)

/-- One draw from a ticket state. -/
def drawFrom : List Nat × Nat → Ticket × (List Nat × Nat)
  | (t :: rest, counter) => (⟨t % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, (rest, counter))
  | ([], counter) => (⟨counter % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, ([], counter + 1))

instance : TicketSource Tickets where
  draw := do
    let (t, s) := drawFrom (← get)
    set s
    pure t

/-- The in-memory runtime over the test ticket source. -/
abbrev Mem := InMemory Rat Tickets

/-- Scripts the next tickets of the in-memory runtime. -/
def memScript (l : List Nat) : Mem Unit :=
  monadLift (modify (fun (p : List Nat × Nat) => (l, p.2)) : Tickets Unit)

/-- The connection, the shared ticket state and the failures. -/
structure Ctx where
  /-- The checked connection. -/
  conn : Conn
  /-- The ticket state both runtimes draw from. -/
  tickets : IO.Ref (List Nat × Nat)
  /-- The failed assertions. -/
  failures : IO.Ref (Array String)

/-- The environment of the PostgreSQL runtime under a host. -/
def Ctx.env (ctx : Ctx) (host : Host Rat) : Env Rat :=
  { host := host
    conn := ctx.conn
    draw := do
      let (t, s) := drawFrom (← ctx.tickets.get)
      ctx.tickets.set s
      pure t }

/-- Scripts the next tickets of the PostgreSQL runtime. -/
def pgScript (ctx : Ctx) (l : List Nat) : Postgres Rat Unit :=
  monadLift (ctx.tickets.modify (fun p => (l, p.2)) : IO Unit)

/-- Records a failed assertion. -/
def fail (ctx : Ctx) (message : String) : Async Unit := ctx.failures.modify (·.push message)

/-- Records `name` as failed unless `ok`. -/
def assertTrue (ctx : Ctx) (name : String) (ok : Bool) : Async Unit := unless ok do fail ctx name

/-- Records `name` as failed unless `actual` equals `expected`. -/
def assertEq {α : Type} [BEq α] [Repr α] (ctx : Ctx) (name : String) (actual expected : α) :
    Async Unit :=
  unless actual == expected do
    fail ctx s!"{name}: expected {repr expected}, got {repr actual}"

/-- Runs a program in memory from `st` under `host`, its counter starting
where the shared ticket state stands, and the same program through
PostgreSQL, which advances the shared state. -/
def runBoth {α : Type} (ctx : Ctx) (host : Host Rat) (st : Store) (mem : Mem α)
    (pg : Postgres Rat α) : Async (Except Savi.Error (α × Store) × Except Error α) := do
  let (_, counter) ← ctx.tickets.get
  let memResult := (InMemory.run mem host st).run' ([], counter)
  let pgResult ← pg.run (ctx.env host)
  pure (memResult, pgResult)

/-- Runs a program both ways and asserts the same result, returning it with
the in-memory store after it. -/
def both {α : Type} [BEq α] [Repr α] (ctx : Ctx) (name : String) (host : Host Rat) (st : Store)
    (mem : Mem α) (pg : Postgres Rat α) : Async (Option (α × Store)) := do
  match ← runBoth ctx host st mem pg with
  | (.ok (a, st'), .ok b) =>
    assertEq ctx name b a
    pure (some (a, st'))
  | (.error e, _) =>
    fail ctx s!"{name}: refused in memory with {repr e}"
    pure none
  | (_, .error e) =>
    fail ctx s!"{name}: failed through PostgreSQL with {repr e}"
    pure none

/-- Runs a refusal both ways and asserts the expected refusal on each side
and, for a refusal addressing a study, that the study reads the same after
it: nothing was written. -/
def refused (ctx : Ctx) (host : Host Rat) (st : Store) (observe : Option StudyId)
    (r : Scripts.Refusal) : Async Unit := do
  match ← runBoth ctx host st (r.program Mem memScript) (r.program (Postgres Rat) (pgScript ctx)) with
  | (.error e, .error e') =>
    assertEq ctx s!"refusal: {r.name} in memory" e r.expected
    assertEq ctx s!"refusal: {r.name} through PostgreSQL" e'.refused? (some r.expected)
  | (.ok _, _) => fail ctx s!"refusal: {r.name} succeeded in memory"
  | (_, .ok _) => fail ctx s!"refusal: {r.name} succeeded through PostgreSQL"
  if let some id := observe then
    let _ ← both ctx s!"refusal: {r.name}: nothing written" host st (Runtime.read id)
      (Runtime.read id)

/-- Runs stages of refusals: each setup both ways from the store so far,
then its refusals on the study it yields; returns the in-memory store after
the setups. -/
def runStages (ctx : Ctx) (host : Host Rat) (st : Store) (id : StudyId)
    (stages : List Scripts.Stage) : Async Store := do
  let mut st := st
  let mut current := id
  for stage in stages do
    match ← both ctx s!"stage: {stage.name}" host st (stage.setup Mem current memScript)
        (stage.setup (Postgres Rat) current (pgScript ctx)) with
    | none => pure ()
    | some (next, st') =>
      st := st'
      current := next
      for r in stage.refusals next do
        refused ctx host st (some next) r
  pure st

/-- Runs a program through PostgreSQL only. -/
def pgOnly {α : Type} (ctx : Ctx) (name : String) (pg : Postgres Rat α) : Async (Option α) := do
  match ← pg.run (ctx.env Scripts.host) with
  | .ok a => pure (some a)
  | .error e =>
    fail ctx s!"{name}: failed through PostgreSQL with {repr e}"
    pure none

/-- Asserts that the report of the loaded store equals the in-memory report,
that the shipped queries agree with it, that every predicate holds, and
that the specification column decodes to the registered specification. -/
def reports (ctx : Ctx) (name : String) (st : Store) (id : StudyId) : Async Unit := do
  match st.study id with
  | none => fail ctx s!"{name}: no study in memory"
  | some s =>
    let mem := Report.ofStore st s
    match ← (check ctx.conn id).run, ← (checkSql ctx.conn id).run with
    | .ok lean, .ok sql =>
      assertEq ctx s!"{name}: report of the loaded store" lean mem
      assertEq ctx s!"{name}: report of the shipped queries" sql lean
      assertTrue ctx s!"{name}: every predicate holds" lean.all
    | .error e, _ => fail ctx s!"{name}: check failed with {repr e}"
    | _, .error e => fail ctx s!"{name}: checkSql failed with {repr e}"
    match ← (transaction ctx.conn true fun session => load session id).run with
    | .ok loaded =>
      assertEq ctx s!"{name}: specification column" ((loaded.study id).map (·.specification))
        (some s.specification)
    | .error e => fail ctx s!"{name}: load failed with {repr e}"

/-- Check the protocol order on the loaded study and through the violation query. -/
def checkOrder (ctx : Ctx) (name : String) (id : StudyId) (expected : Bool) : Async Unit := do
  match ← (checkAdmissionsOrdered ctx.conn id).run, ← (checkAdmissionsOrderedSql ctx.conn id).run with
  | .ok lean, .ok sql =>
    assertEq ctx s!"{name}: loaded order" lean expected
    assertEq ctx s!"{name}: SQL order" sql lean
  | .error e, _ => fail ctx s!"{name}: checkAdmissionsOrdered failed with {repr e}"
  | _, .error e => fail ctx s!"{name}: checkAdmissionsOrderedSql failed with {repr e}"

/-- Asserts that the shipped queries agree with the predicates on a study
and that the named predicate has the expected value. -/
def agree (ctx : Ctx) (name : String) (id : StudyId) (field : Report → Bool) (expected : Bool) :
    Async Unit := do
  match ← (check ctx.conn id).run, ← (checkSql ctx.conn id).run with
  | .ok lean, .ok sql =>
    assertEq ctx s!"corrupt: {name}: shipped queries agree" sql lean
    assertEq ctx s!"corrupt: {name}: predicate" (field lean) expected
  | .error e, _ => fail ctx s!"corrupt: {name}: check failed with {repr e}"
  | _, .error e => fail ctx s!"corrupt: {name}: checkSql failed with {repr e}"

/-- Runtime permits skipping an eligible enrollment. The protocol order check rejects
this gap, while accepting a roster that omits only excluded or unselected units. -/
def orderSection (ctx : Ctx) : Async Unit := do
  for skip in [false, true] do
    let name := if skip then "skipped enrollment" else "ordered admissions"
    let some id ← pgOnly ctx name (do
      let id ← Runtime.register Scripts.ratioSpec
      pgScript ctx [0, 0, 0, 2 ^ 52, 0]
      let _ ← Runtime.enroll id (Scripts.unit "0") Scripts.plain
      let _ ← Runtime.enroll id (Scripts.unit "1") Scripts.plain
      let _ ← Runtime.enroll id (Scripts.unit "late") Scripts.late
      let _ ← Runtime.enroll id (Scripts.unit "unselected") Scripts.plain
      unless skip do
        Runtime.score id (Scripts.unit "0") none 1
        let _ ← Runtime.admit id (Scripts.unit "0")
      Runtime.score id (Scripts.unit "1") none 1
      let _ ← Runtime.admit id (Scripts.unit "1")
      let _ ← Scripts.admitScored id "2" 1
      pure id) | continue
    agree ctx name id Report.all true
    checkOrder ctx name id (!skip)

/-- Asserts that the shipped queries agree with the predicates on a study
and that the named predicate fails. -/
def corrupted (ctx : Ctx) (name : String) (id : StudyId) (field : Report → Bool) : Async Unit :=
  agree ctx name id field false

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

/-- A `bytea` literal of a digest. -/
def bytea (d : Digest) : String := s!"decode('{d.toHexString}', 'hex')"

/-- The literal of the all-zero digest. -/
def zeros : String := bytea Scripts.digest0

/-- What the scored program left: its outcome and the in-memory store. -/
structure Scored where
  /-- The outcome. -/
  out : Scripts.ScoredOutcome
  /-- The in-memory store. -/
  st : Store

/-- The scored study, its assertions on exact rationals, its reports and its
refusals. -/
def scoredSection (ctx : Ctx) : Async (Option Scored) := do
  let some (out, st) ← both ctx "scored" Scripts.host (Store.initial [])
      (Scripts.scored Mem) (Scripts.scored (Postgres Rat)) | pure none
  assertEq ctx "scored: admissions" out.admitted [none, none, none]
  assertEq ctx "scored: first components" out.e1.components [2, 3 / 2]
  assertEq ctx "scored: first evidence" out.e1.evidence (7 / 4)
  assertEq ctx "scored: first decision" out.e1.decision .continue
  assertEq ctx "scored: first prefix digest" out.e1.prefixDigest (digest [.scored 2])
  assertEq ctx "scored: resume equals the stored evaluation" out.resumed1 out.e1
  assertEq ctx "scored: resume after an admission continues" out.resumed2.components [3, 15 / 8]
  assertEq ctx "scored: resume after an admission decides nothing" out.resumed2.decision .continue
  assertEq ctx "scored: second components" out.e2.components [3, 15 / 8]
  assertEq ctx "scored: second evidence" out.e2.evidence (39 / 16)
  assertEq ctx "scored: second decision" out.e2.decision .rejectNull
  assertEq ctx "scored: third repeats the terminal decision" out.e3.decision .rejectNull
  assertEq ctx "scored: third components" out.e3.components [3 / 2, 45 / 32]
  assertEq ctx "scored: third verdicts stored verbatim" out.e3.verdicts Scripts.fails
  assertEq ctx "scored: resume after the terminal decision" out.resumed3 out.e3
  assertEq ctx "scored: study terminal" out.view.study.status .terminal
  assertEq ctx "scored: terminal evaluation" out.view.study.terminalEvaluation (some out.e2.id)
  assertEq ctx "scored: clipped score stored" (out.view.scores.map (·.value)) [2, 1, -1]
  assertEq ctx "scored: clipped flag" (out.view.scores.map (·.clipped)) [true, false, false]
  assertEq ctx "scored: evaluations" out.view.evaluations.length 3
  assertEq ctx "scored: runtime digest" out.e2.runtimeDigest runtimeDigest
  reports ctx "scored" st out.id
  let st ← runStages ctx Scripts.host st out.id Scripts.scoredStages
  reports ctx "scored: after the stages" st out.id
  pure (some ⟨out, st⟩)

/-- The vetoed, exhausted, paired, assigned, allocation and predictable
studies with their assertions and reports. -/
def designSections (ctx : Ctx) : Async Unit := do
  if let some ((id, e), st) ← both ctx "veto" Scripts.host (Store.initial [])
      (Scripts.veto Mem) (Scripts.veto (Postgres Rat)) then
    assertEq ctx "veto: decision" e.decision (.vetoed ["c1"])
    assertEq ctx "veto: evidence" e.evidence (25 / 8)
    reports ctx "veto" st id
  if let some ((id, e2, e3), st) ← both ctx "exhausted" Scripts.host (Store.initial [])
      (Scripts.exhausted Mem) (Scripts.exhausted (Postgres Rat)) then
    assertEq ctx "exhausted: continue below the maximum" e2.decision .continue
    assertEq ctx "exhausted: decision at the maximum" e3.decision .exhausted
    reports ctx "exhausted" st id
  if let some (out, st) ← both ctx "paired" Scripts.host (Store.initial [])
      (Scripts.paired Mem) (Scripts.paired (Postgres Rat)) then
    assertEq ctx "paired: admissions" out.admitted [none, some "negative", some "late"]
    assertEq ctx "paired: candidate score clipped" (out.view.scores.map (·.value))
      [0, 2, -1, 2, 0, 1, 0, 1]
    assertEq ctx "paired: exclusions" (out.view.exclusions.map fun x => (x.unit.value, x.rule))
      [("u2", "negative"), ("u3", "late")]
    assertEq ctx "paired: admitted units" (out.view.admissions.map (·.unit.value)) ["u1", "u4"]
    assertEq ctx "paired: evidence" out.e.evidence (39 / 16)
    assertEq ctx "paired: decision" out.e.decision .rejectNull
    assertEq ctx "paired: excluded unit reported again" out.again (some "negative")
    reports ctx "paired" st out.id
  if let some (out, st) ← both ctx "assigned" Scripts.host (Store.initial [])
      (Scripts.assigned Mem memScript) (Scripts.assigned (Postgres Rat) (pgScript ctx)) then
    let p : Rat := 6004799503160661 / 9007199254740992
    assertEq ctx "assigned: first propensity" out.en1.propensity (some (1 / 2))
    assertEq ctx "assigned: first arm" out.en1.arm (some .candidate)
    assertEq ctx "assigned: first evidence" out.e1.evidence 2
    assertEq ctx "assigned: second propensity" out.en2.propensity (some p)
    assertEq ctx "assigned: second arm" out.en2.arm (some .baseline)
    assertEq ctx "assigned: second ticket" out.en2.ticket.value (2 ^ 53 - 1)
    assertEq ctx "assigned: second evidence" out.e2.evidence 1
    reports ctx "assigned" st out.id
  if let some ((a, b, en1, en2), st) ← both ctx "allocation" Scripts.host (Store.initial [])
      (Scripts.allocation Mem memScript) (Scripts.allocation (Postgres Rat) (pgScript ctx)) then
    assertEq ctx "allocation: scored records no arm" en1.arm none
    assertEq ctx "allocation: paired records the arm" en2.arm (some .candidate)
    assertEq ctx "allocation: paired records the propensity" en2.propensity (some (1 / 2))
    reports ctx "allocation: scored" st a
    reports ctx "allocation: paired" st b
  if let some ((id, e), st) ← both ctx "predictable" Scripts.host (Store.initial [])
      (Scripts.predictable Mem) (Scripts.predictable (Postgres Rat)) then
    assertEq ctx "predictable: components" e.components [15 / 8]
    assertEq ctx "predictable: evidence" e.evidence (15 / 8)
    reports ctx "predictable" st id

/-- The conditions study: through PostgreSQL the verdicts submitted out of
name order are stored and returned in code-point order, the failing names
of the decision with them, and the evaluation returned is the row `read`
and `resume` yield; in memory with the verdicts submitted in that order the
outcome is the same, and with the verdicts as submitted the in-memory
runtime keeps submission order. -/
def conditionsSection (ctx : Ctx) : Async Unit := do
  match ← runBoth ctx Scripts.host (Store.initial [])
      (Scripts.conditions Mem Scripts.sortedVerdicts)
      (Scripts.conditions (Postgres Rat) Scripts.mixedVerdicts) with
  | (.ok (mem, st), .ok pg) =>
    assertEq ctx "conditions: unsorted verdicts through PostgreSQL equal sorted verdicts in memory"
      pg mem
    assertEq ctx "conditions: verdicts in code-point order" pg.e.verdicts Scripts.sortedVerdicts
    assertEq ctx "conditions: the runtime's order" (sortVerdicts Scripts.mixedVerdicts)
      Scripts.sortedVerdicts
    assertEq ctx "conditions: decision" pg.e.decision (.vetoed ["a-2", "a2"])
    assertEq ctx "conditions: read yields the returned evaluation" pg.view.evaluations [pg.e]
    assertEq ctx "conditions: resume yields the returned evaluation" pg.resumed pg.e
    assertEq ctx "conditions: study terminal" pg.view.study.terminalEvaluation (some pg.e.id)
    reports ctx "conditions" st mem.id
  | (.error e, _) => fail ctx s!"conditions: refused in memory with {repr e}"
  | (_, .error e) => fail ctx s!"conditions: failed through PostgreSQL with {repr e}"
  let (_, counter) ← ctx.tickets.get
  match (InMemory.run (Scripts.conditions Mem Scripts.mixedVerdicts) Scripts.host
      (Store.initial [])).run' ([], counter) with
  | .ok (mem, _) =>
    assertEq ctx "conditions: memory keeps submission order" mem.e.verdicts Scripts.mixedVerdicts
    assertEq ctx "conditions: memory names in submission order" mem.e.decision
      (.vetoed ["a2", "a-2"])
  | .error e => fail ctx s!"conditions: refused in memory with {repr e}"

/-- The refusals on a fresh store, the stages on a ratio study and the
refusals under the other host. -/
def refusalSections (ctx : Ctx) : Async Unit := do
  for r in Scripts.freshRefusals do
    refused ctx Scripts.host (Store.initial []) none r
  refused ctx { Scripts.host with stakeRule := none } (Store.initial []) none
    ⟨"no stake rule supplied", fun _ _ _ _ => do let _ ← Runtime.register Scripts.predictableSpec,
      .stakeRuleMismatch⟩
  refused ctx { Scripts.host with stakeRule := some ⟨Scripts.digest1, []⟩ } (Store.initial []) none
    ⟨"stake rule without a component",
      fun _ _ _ _ => do let _ ← Runtime.register Scripts.predictableSpec, .stakeRuleMismatch⟩
  let some (id, st) ← both ctx "ratio" Scripts.host (Store.initial [])
      (Runtime.register Scripts.ratioSpec) (Runtime.register Scripts.ratioSpec) | pure ()
  let st ← runStages ctx Scripts.host st id Scripts.ratioStages
  for r in Scripts.hostRefusals id do
    refused ctx Scripts.otherHost st (some id) r
  reports ctx "ratio" st id
  let some (twin, st) ← both ctx "twin" Scripts.host st
      (do memScript [2 ^ 52 + 1, 2 ^ 52 + 2, 2 ^ 52 + 3]; Runtime.register Scripts.scoredSpec)
      (do pgScript ctx [2 ^ 52 + 1, 2 ^ 52 + 2, 2 ^ 52 + 3]; Runtime.register Scripts.scoredSpec) | pure ()
  refused ctx Scripts.host st (some twin) ⟨"duplicate study",
    fun _ _ _ script => do script [2 ^ 52 + 1, 2 ^ 52 + 2, 2 ^ 52 + 3]; let _ ← Runtime.register Scripts.scoredSpec,
    .duplicateStudy⟩
  refused ctx Scripts.host st (some twin) ⟨"duplicate study before missing account",
    fun _ _ _ script => do
      script [2 ^ 52 + 1, 2 ^ 52 + 2, 2 ^ 52 + 3]
      let _ ← Runtime.register Scripts.budgetSpec,
    .duplicateStudy⟩

/-- A repeated draw can be ignored on a cache hit, but cannot name a
rebuilt or newly stored evaluation, even in a different study. -/
def evaluationIdentitySection (ctx : Ctx) : Async Unit := do
  let tickets := [2 ^ 52, 17, 18]
  let setup (m : Type → Type) [Monad m] [Runtime m] (script : List Nat → m Unit) :
      m (StudyId × StudyId × Evaluation × Evaluation) := do
    let id ← Runtime.register Scripts.scoredSpec
    let other ← Runtime.register Scripts.scoredSpec
    script tickets
    let stored ← Runtime.evaluate id Scripts.holds
    script tickets
    let hit ← Runtime.resume id
    let _ ← Scripts.admitScored id "u1" 2
    pure (id, other, stored, hit)
  let some ((id, other, stored, hit), st) ← both ctx "evaluation identities" Scripts.host
      (Store.initial []) (setup Mem memScript) (setup (Postgres Rat) (pgScript ctx)) | pure ()
  assertEq ctx "repeated tickets: cache hit" hit stored
  assertEq ctx "repeated tickets: stored evidence" stored.evidence 1
  for study in [id, other] do
    refused ctx Scripts.host st (some study) ⟨s!"duplicate identity at resume of {study.value}",
      fun _ _ _ script => do script tickets; let _ ← Runtime.resume study,
      .duplicateEvaluation⟩
    refused ctx Scripts.host st (some study) ⟨s!"duplicate identity at evaluation of {study.value}",
      fun _ _ _ script => do script tickets; let _ ← Runtime.evaluate study Scripts.holds,
      .duplicateEvaluation⟩
  let some (rebuilt, _) ← both ctx "fresh tickets: rebuild" Scripts.host st
      (Runtime.resume id) (Runtime.resume id) | pure ()
  assertEq ctx "fresh tickets: rebuilt evidence" rebuilt.evidence (7 / 4)
  assertTrue ctx "fresh tickets: distinct identity" (rebuilt.id != stored.id)
  let some (otherStored, st) ← both ctx "other study: evaluate" Scripts.host st
      (Runtime.evaluate other Scripts.holds) (Runtime.evaluate other Scripts.holds) | pure ()
  let some (otherHit, _) ← both ctx "other study: resume" Scripts.host st
      (do memScript tickets; Runtime.resume other)
      (do pgScript ctx tickets; Runtime.resume other) | pure ()
  assertEq ctx "cache hit ignores an identity from another study" otherHit otherStored
  refused ctx Scripts.host st (some other) ⟨"duplicate identity before duplicate prefix",
    fun _ _ _ script => do script tickets; let _ ← Runtime.evaluate other Scripts.holds,
    .duplicateEvaluation⟩

/-- Only nonnegative bounds can be created through the managed connection. -/
def budgetBoundsSection (ctx : Ctx) : Async Unit := do
  let negative : ErrorBudget := ⟨⟨"negative-bound"⟩, -1 / 2⟩
  let zero : ErrorBudget := ⟨⟨"zero-bound"⟩, 0⟩
  match ← (createBudget ctx.conn negative).run with
  | .error (.corrupt "error_budgets" "bound" "negative") => pure ()
  | other => fail ctx s!"budget: expected a negative bound refusal, got {repr other}"
  match ← (createBudget ctx.conn zero).run with
  | .ok () => pure ()
  | .error e => fail ctx s!"budget: creating a zero bound failed with {repr e}"
  match ← (transaction ctx.conn true loadBudgets).run with
  | .ok budgets =>
    assertTrue ctx "budget: negative account absent" !(budgets.any (·.id == negative.id))
    assertTrue ctx "budget: zero bound stored" (budgets.contains zero)
  | .error e => fail ctx s!"budget: reading bounds failed with {repr e}"

/-- Two studies charge the account and a third is refused. Both audits
distinguish a missing or incorrect charge from an equivalent fraction. -/
def budgetSection (ctx : Ctx) : Async Unit := do
  match ← (createBudget ctx.conn ⟨Scripts.account, 1 / 10⟩).run with
  | .error e => fail ctx s!"budget: creating the account failed with {repr e}"
  | .ok () => pure ()
  let some ((a, b), st) ← both ctx "budget" Scripts.host (Store.initial Scripts.budgets)
      (Scripts.budget Mem) (Scripts.budget (Postgres Rat)) | pure ()
  assertEq ctx "budget: charged" (st.charged Scripts.account) (1 / 10)
  for r in Scripts.budgetRefusals do
    refused ctx Scripts.host st none r
  reports ctx "budget: first" st a
  reports ctx "budget: second" st b
  let other : AccountId := ⟨"other"⟩
  match ← (createBudget ctx.conn ⟨other, 1 / 10⟩).run with
  | .error e => fail ctx s!"budget: creating the other account failed with {repr e}"
  | .ok () => pure ()
  let charge (account : AccountId) (num den : Nat) :=
    "insert into savi.error_budget_charges (account_id, study_id, alpha_numerator, alpha_denominator)" ++
      s!" values ('{account.value}', '{a.value}', {num}, {den})"
  expectSqlState ctx "database: second charge of a study" (charge Scripts.account 1 20) "23505"
  let remove := s!"delete from savi.error_budget_charges where study_id = '{a.value}'"
  exec ctx "budget: remove first charge" remove
  corrupted ctx "missing charge" a (·.chargesComplete)
  corrupted ctx "missing charge fails the report" a Report.all
  agree ctx "second study still charged" b Report.all true
  for (name, sql) in [("wrong alpha", charge Scripts.account 1 21),
      ("wrong account", charge other 1 20)] do
    exec ctx s!"budget: {name}" sql
    corrupted ctx name a (·.chargesComplete)
    corrupted ctx s!"{name} fails the report" a Report.all
    exec ctx "budget: remove incorrect charge" remove
  exec ctx "budget: equivalent charge" (charge Scripts.account 2 40)
  reports ctx "budget: equivalent charge" st a

/-- The direct study, whose outcome the fresh connection resumes. -/
def directSection (ctx : Ctx) : Async (Option ((StudyId × Evaluation × StudyView) × Store)) := do
  let some (out, st) ← both ctx "direct" Scripts.host (Store.initial [])
      (Scripts.direct Mem) (Scripts.direct (Postgres Rat)) | pure none
  let (id, e, view) := out
  assertEq ctx "direct: components" e.components [3 / 2, 3 / 2]
  assertEq ctx "direct: evidence" e.evidence (3 / 2)
  assertEq ctx "direct: values stored as is" (view.scores.map (·.value)) [3, 1 / 2]
  reports ctx "direct" st id
  pure (some (out, st))

/-- After a fresh connection: the resumption equals the stored evaluation,
a further admission is evaluated by continuing the stored row, and the read
view agrees. -/
def freshSection (ctx : Ctx) (direct : (StudyId × Evaluation × StudyView) × Store) : Async Unit := do
  let ((id, e, _), st) := direct
  let some (resumed, _) ← both ctx "fresh: resume" Scripts.host st
      (Runtime.resume id) (Runtime.resume id) | pure ()
  assertEq ctx "fresh: resume equals the stored evaluation" resumed e
  let some (e', st') ← both ctx "fresh: evaluate" Scripts.host st
      (do let _ ← Scripts.admitScored id "u3" 1; Runtime.evaluate id Scripts.holds)
      (do let _ ← Scripts.admitScored id "u3" 1; Runtime.evaluate id Scripts.holds) | pure ()
  assertEq ctx "fresh: continued components" e'.components
    (Scripts.directSpec.evaluate Scripts.directSpec.stakes.rules
      [.direct 3, .direct (1 / 2), .direct 1])
  assertEq ctx "fresh: continued evidence" e'.evidence (3 / 2)
  let some _ ← both ctx "fresh: read" Scripts.host st' (Runtime.read id) (Runtime.read id) | pure ()
  reports ctx "fresh" st' id

/-- The rules the database enforces, each refused with its SQLSTATE. -/
def databaseSection (ctx : Ctx) (scored : Scored) : Async Unit := do
  let id := scored.out.id.value
  let some _ ← pgOnly ctx "database: enroll a unit for the raw scores"
      (Runtime.enroll scored.out.id (Scripts.unit "raw1") Scripts.plain) | pure ()
  expectSqlState ctx "database: zero denominator"
    s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, 1, 0, false)"
    "23514"
  expectSqlState ctx "database: negative denominator"
    s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, 1, -1, false)"
    "23514"
  expectSqlState ctx "database: NaN denominator"
    s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, 1, 'NaN', false)"
    "23514"
  expectSqlState ctx "database: infinite denominator"
    s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, 1, 'Infinity', false)"
    "23514"
  expectSqlState ctx "database: fractional denominator"
    s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, 1, 1.5, false)"
    "23514"
  for numerator in ["1.5", "'NaN'", "'Infinity'", "'-Infinity'"] do
    expectSqlState ctx s!"database: invalid score numerator {numerator}"
      s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id}', 'raw1', null, {numerator}, 1, false)"
      "23514"
  expectSqlState ctx "database: fractional propensity numerator"
    s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id}', 100, 'raw2', 0, true, 'candidate', 1.5, 2)"
    "23514"
  expectSqlState ctx "database: fractional evidence numerator"
    s!"insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values (gen_random_uuid(), '{id}', 9, {zeros}, 1.5, 1, 'continue', {zeros}, now())"
    "23514"
  expectSqlState ctx "database: fractional component numerator"
    s!"insert into savi.evaluation_components (evaluation_id, component, wealth_numerator, wealth_denominator) values ('{scored.out.e1.id.value}', 9, 1.5, 1)"
    "23514"
  expectSqlState ctx "database: fractional budget numerator"
    "insert into savi.error_budgets (id, bound_numerator, bound_denominator) values ('fractional', 1.5, 1)"
    "23514"
  expectSqlState ctx "database: fractional charge numerator"
    s!"insert into savi.error_budget_charges (account_id, study_id, alpha_numerator, alpha_denominator) values ('account', '{id}', 1.5, 1)"
    "23514"
  expectSqlState ctx "database: arm without a propensity"
    s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id}', 100, 'raw2', 0, true, 'candidate', null, null)"
    "23514"
  expectSqlState ctx "database: propensity without an arm"
    s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id}', 100, 'raw2', 0, true, null, 1, 2)"
    "23514"
  expectSqlState ctx "database: zero propensity denominator"
    s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id}', 100, 'raw2', 0, true, 'candidate', 1, 0)"
    "23514"
  expectSqlState ctx "database: ticket beyond the space"
    s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id}', 100, 'raw2', 9007199254740992, true, null, null, null)"
    "23514"
  expectSqlState ctx "database: second evaluation at a prefix length"
    s!"insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values (gen_random_uuid(), '{id}', 1, {zeros}, 1, 1, 'continue', {bytea runtimeDigest}, now())"
    "23505"
  expectSqlState ctx "database: admission of a unit not enrolled"
    s!"insert into savi.admissions (study_id, position, unit_id) values ('{id}', 9, 'nobody')"
    "23503"
  expectSqlState ctx "database: update of an enrollment"
    s!"update savi.enrollments set selected = selected where study_id = '{id}'"
    "23000"
  expectSqlState ctx "database: update of a specification"
    s!"update savi.studies set specification = '\{}' where id = '{id}'"
    "23000"
  expectSqlState ctx "database: status of a terminal study"
    s!"update savi.studies set status = 'active', terminal_evaluation = null where id = '{id}'"
    "23000"
  expectSqlState ctx "database: study registered terminal"
    s!"insert into savi.studies (id, specification, specification_digest, score_digest, status, terminal_evaluation, registered_at) values (gen_random_uuid(), '\{}', {zeros}, {zeros}, 'terminal', null, now())"
    "23514"
  let ambiguous : StudyId := ⟨"eeeeeeee-eeee-4eee-8eee-eeeeeeeeeeee"⟩
  let fixed := Json.specToText Scripts.pairedAllocationSpec
  let adaptive := (Json.encodeAllocation (.adaptive (1 / 4))).compress
  exec ctx "database: ambiguous allocation specification"
    s!"insert into savi.studies (id, specification, specification_digest, score_digest, status, registered_at) values ('{ambiguous.value}', jsonb_set('{fixed}', array['allocation'], ('{fixed}'::jsonb -> 'allocation') || '{adaptive}'::jsonb), {zeros}, {zeros}, 'active', now())"
  for audit in [check, checkSql] do
    match ← (audit ctx.conn ambiguous).run with
    | .error (.corrupt "studies" "specification" _) => pure ()
    | other => fail ctx s!"database: expected ambiguous allocation refusal, got {repr other}"
  if let some (active, continuing) ← pgOnly ctx "database: active study" (do
      let active ← Runtime.register Scripts.scoredSpec
      let e ← Runtime.evaluate active Scripts.holds
      pure (active, e)) then
    for (name, eid) in [("another study's terminal evaluation", scored.out.e2.id),
        ("a continuing evaluation", continuing.id)] do
      expectSqlState ctx s!"database: {name}"
        s!"update savi.studies set status = 'terminal', terminal_evaluation = '{eid.value}' where id = '{active.value}'"
        "23000"
  match ← (ctx.conn.withSession fun session => DbM.query (MarkTerminal.run session
      { id, terminalEvaluation := scored.out.e2.id.value })).run with
  | .ok result => assertEq ctx "database: mark_terminal a second time" result.tag "UPDATE 0"
  | .error e => fail ctx s!"database: mark_terminal failed with {repr e}"

/-- Keep a deciding evaluation's study active so the same terminal update
can be attempted with and without a change in the JSONB number's scale. -/
def specificationScaleSection (ctx : Ctx) : Async Unit := do
  let spec := { Scripts.scoredSpec with minAdmitted := 1, maxAdmitted := 1 }
  let some (id, e) ← pgOnly ctx "specification scale: deciding evaluation" (do
      let id ← Runtime.register spec
      let _ ← Scripts.admitScored id "u1" 0
      let eid : EvaluationId := ⟨← identity⟩
      studyOp id fun host id st => do
        let (e, next) ← st.evaluate host id Scripts.holds eid
        pure ((id, e), { next with studies := st.studies })) | return
  assertEq ctx "specification scale: decision" e.decision .exhausted
  let terminal := s!"status = 'terminal', terminal_evaluation = '{e.id.value}'"
  expectSqlState ctx "specification scale: changing minAdmitted from 1 to 1.0"
    s!"update savi.studies set {terminal}, \
       specification = jsonb_set(specification, array['minAdmitted'], '1.0'::jsonb) \
       where id = '{id.value}'" "23000"
  exec ctx "specification scale: unchanged specification"
    s!"update savi.studies set {terminal} where id = '{id.value}'"
  let some view ← pgOnly ctx "specification scale: reload" (Runtime.read id) | return
  assertEq ctx "specification scale: readable specification" view.study.specification spec
  assertEq ctx "specification scale: terminal evaluation" view.study.terminalEvaluation (some e.id)

/-- A study registered through PostgreSQL only, for corruption. -/
def fresh (ctx : Ctx) (name : String) (spec : StudySpec) : Async (Option StudyId) :=
  pgOnly ctx s!"corrupt: {name}: registration" (Runtime.register spec)

/-- An enrollment row inserted raw. -/
def rawEnrollment (id : StudyId) (ordinal : Nat) (unit : String) (ticket : Nat) (selected : Bool)
    (arm num den : String) : String :=
  s!"insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator) values ('{id.value}', {ordinal}, '{unit}', {ticket}, {selected}, {arm}, {num}, {den})"

/-- The values of a `vetoed` evaluation row inserted raw at a prefix
length, with the all-zero prefix digest and evidence `1`. -/
def rawVetoedRow (id : StudyId) (evaluation : String) (prefixLength : Nat) : String :=
  s!"('{evaluation}', '{id.value}', {prefixLength}, {zeros}, 1, 1, 'vetoed', {bytea runtimeDigest}, now())"

/-- The insertion of a `vetoed` evaluation row, to which further rows may be
appended. -/
def rawVetoed (id : StudyId) (evaluation : String) (prefixLength : Nat) : String :=
  "insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values " ++
    rawVetoedRow id evaluation prefixLength

/-- The values of verdict rows of an evaluation, each a condition name with
whether it holds. -/
def rawVerdictRows (evaluation : String) (verdicts : List (String × Bool)) : String :=
  ", ".intercalate (verdicts.map fun (name, holds) =>
    s!"('{evaluation}', '{name}', {holds}, {zeros})")

/-- The insertion of verdict rows, to which further rows may be appended. -/
def rawVerdicts (evaluation : String) (verdicts : List (String × Bool)) : String :=
  "insert into savi.verdicts (evaluation_id, condition, holds, inputs_digest) values " ++
    rawVerdictRows evaluation verdicts

/-- An otherwise sound replay at a pre-terminal prefix cannot suppress a
rejection or a veto. Every row must carry the registered verdicts, including
rows that only repeat a terminal decision. -/
def decisionAuditSection (ctx : Ctx) : Async Unit := do
  for (name, verdicts) in [("suppressed rejection", Scripts.holds),
      ("suppressed veto", Scripts.fails)] do
    let some (id, replay) ← pgOnly ctx name (do
        let id ← Runtime.register Scripts.scoredSpec
        let _ ← Scripts.admitScored id "u1" 2
        let _ ← Scripts.admitScored id "u2" 2
        let replay ← Runtime.resume id
        let _ ← Scripts.admitScored id "u3" 2
        let _ ← Runtime.evaluate id Scripts.holds
        pure (id, replay)) | continue
    let e := { replay with verdicts }
    match ← (transaction ctx.conn false fun session =>
        write session ⟨[], [], [], [], [], [(id, e)], [], []⟩).run with
    | .ok () =>
      agree ctx s!"{name}: evidence" id (·.evaluationsSound) true
      agree ctx s!"{name}: absorption" id (·.evaluationsAbsorbing) true
      corrupted ctx name id (·.evaluationsDecided)
    | .error err => fail ctx s!"{name}: inserting the replay failed with {repr err}"
  if let some out ← pgOnly ctx "missing post-terminal verdict" (Scripts.scored (Postgres Rat)) then
    exec ctx "remove the post-terminal verdict"
      s!"delete from savi.verdicts where evaluation_id = '{out.e3.id.value}'"
    corrupted ctx "missing post-terminal verdict" out.id (·.evaluationsDecided)

/-- Fixed allocations round upward on the ticket grid and assign at least
one ticket to each arm. Both audits compare the exact grid fraction even
when the configured allocation differs from a grid point by less than the
precision of a PostgreSQL decimal division. -/
def fixedGridAuditSection (ctx : Ctx) : Async Unit := do
  let space : Nat := 2 ^ 53
  let epsilon : Rat := 1 / 10 ^ 80
  let cases : List (String × Rat × Nat) := [
    ("below one ticket", epsilon, 1),
    ("just above one half", 1 / 2 + epsilon, 2 ^ 52 + 1),
    ("one third", 1 / 3, (space + 2) / 3),
    ("just below one", 1 - epsilon, space - 1)]
  for (name, c, count) in cases do
    let spec := { Scripts.pairedAllocationSpec with allocation := some (.fixed c) }
    let some (id, e) ← pgOnly ctx name (do
        let id ← Runtime.register spec
        let e ← Runtime.enroll id (Scripts.unit "on-grid") Scripts.plain
        pure (id, e)) | continue
    assertEq ctx s!"fixed grid: {name}: propensity" e.propensity (some ((count : Rat) / space))
    agree ctx s!"fixed grid: {name}" id (·.propensitiesWithinFloor) true
    if count = 2 ^ 52 + 1 then
      exec ctx "fixed grid: rounded downward"
        (rawEnrollment id 1 "rounded-down" 0 true "'candidate'" "1" "2")
      corrupted ctx "fixed grid: rounded downward" id (·.propensitiesWithinFloor)

  let account : AccountId := ⟨"oversized-products"⟩
  let spec := { Scripts.pairedAllocationSpec with budgetAccount := some account }
  match ← (createBudget ctx.conn ⟨account, spec.alpha⟩).run with
  | .error e => fail ctx s!"oversized audit products: creating the account failed with {repr e}"
  | .ok () => pure ()
  if let some id ← fresh ctx "oversized audit products" spec then
    -- Both stored integers fit NUMERIC while multiplying either by 2^53 exceeds its range.
    let large (n : Nat) := s!"('{n}' || repeat('0', 131071))::numeric"
    exec ctx "oversized audit products: record one half"
      (rawEnrollment id 0 "large-half" 0 true "'candidate'" (large 1) (large 2))
    expectSqlState ctx "oversized audit products: PostgreSQL cross-product overflow"
      s!"select propensity_numerator * 9007199254740992 from savi.enrollments where study_id = '{id.value}'"
      "22003"
    agree ctx "oversized audit products: on the ticket grid" id (·.propensitiesOnGrid) true
    agree ctx "oversized audit products: charge loaded" id (·.chargesComplete) true
    agree ctx "oversized audit products: valid report" id Report.all true
    exec ctx "oversized audit products: remove charge"
      s!"delete from savi.error_budget_charges where study_id = '{id.value}'"
    corrupted ctx "oversized audit products: missing charge" id (·.chargesComplete)
    corrupted ctx "oversized audit products: missing charge fails the report" id Report.all
    exec ctx "oversized audit products: record one quarter"
      (rawEnrollment id 1 "large-quarter" 0 true "'candidate'" (large 1) (large 4))
    corrupted ctx "oversized audit products: fixed half recorded as one quarter" id
      (·.propensitiesWithinFloor)

/-- At a pre-terminal veto the row's own verdicts must reproduce the full
loaded decision, including the names of its failing conditions. -/
def vetoNamesAuditSection (ctx : Ctx) : Async Unit := do
  let some (id, replay) ← pgOnly ctx "pre-terminal veto names" (do
      let id ← Runtime.register Scripts.conditionsSpec
      let _ ← Scripts.admitScored id "u1" 2
      let _ ← Scripts.admitScored id "u2" 2
      let replay ← Runtime.resume id
      let _ ← Scripts.admitScored id "u3" 2
      let _ ← Runtime.evaluate id Scripts.mixedVerdicts
      pure (id, replay)) | return
  let verdicts := Scripts.mixedVerdicts.map fun v =>
    if v.name == "a2" then { v with holds := true } else v
  let prior := { replay with decision := .vetoed ["a-2"], verdicts }
  match ← (transaction ctx.conn false fun session =>
      write session ⟨[], [], [], [], [], [(id, prior)], [], []⟩).run with
  | .ok () =>
    agree ctx "pre-terminal veto names: evidence" id (·.evaluationsSound) true
    corrupted ctx "pre-terminal veto with different failing names" id (·.evaluationsDecided)
  | .error err => fail ctx s!"pre-terminal veto names: inserting the replay failed with {repr err}"

/-- A UUID supplied in uppercase addresses the canonical row for writes,
reads and both audit paths. -/
def uppercaseSection (ctx : Ctx) : Async Unit := do
  let some id ← pgOnly ctx "uppercase: register" (do
      pgScript ctx [2 ^ 53 - 1, 2 ^ 53 - 1, 2 ^ 53 - 1]
      Runtime.register Scripts.scoredSpec) | pure ()
  let upper : StudyId := ⟨id.value.toUpper⟩
  assertTrue ctx "uppercase: the UUID spellings differ" (upper != id)
  let some _ ← pgOnly ctx "uppercase: enroll" (Runtime.enroll upper (Scripts.unit "upper") Scripts.plain)
    | pure ()
  let some view ← pgOnly ctx "uppercase: read" (Runtime.read upper) | pure ()
  assertEq ctx "uppercase: canonical row" view.study.id id
  assertEq ctx "uppercase: the write persisted" (view.enrollments.map (·.unit)) [Scripts.unit "upper"]
  agree ctx "uppercase audit" upper Report.all true
  let some _ ← pgOnly ctx "uppercase: skip first unit" (Scripts.admitScored upper "second" 1)
    | pure ()
  checkOrder ctx "uppercase: skipped enrollment" upper false

/-- Stores corrupted by rows the runtime never writes: the shipped queries
agree with the predicates and the corrupted predicate fails; and stores
holding `vetoed` rows the runtime never writes, on which the queries agree
with the predicates whether they hold or fail. -/
def corruptionSection (ctx : Ctx) (scored : Scored) : Async Unit := do
  if let some id ← fresh ctx "enrollmentsDense" Scripts.scoredSpec then
    exec ctx "corrupt: enrollmentsDense" (rawEnrollment id 7 "x" 0 true "null" "null" "null")
    corrupted ctx "enrollmentsDense" id (·.enrollmentsDense)
  if let some id ← fresh ctx "admissionsDense" Scripts.scoredSpec then
    let some _ ← pgOnly ctx "corrupt: admissionsDense: unit"
        (do let _ ← Runtime.enroll id (Scripts.unit "u1") Scripts.plain
            Runtime.score id (Scripts.unit "u1") none 1) | pure ()
    exec ctx "corrupt: admissionsDense"
      s!"insert into savi.admissions (study_id, position, unit_id) values ('{id.value}', 5, 'u1')"
    corrupted ctx "admissionsDense" id (·.admissionsDense)
    checkOrder ctx "missing position zero" id false
  if let some id ← fresh ctx "admittedNotExcluded" Scripts.scoredSpec then
    let some _ ← pgOnly ctx "corrupt: admittedNotExcluded: unit"
        (Scripts.admitScored id "u1" 1) | pure ()
    exec ctx "corrupt: admittedNotExcluded"
      s!"insert into savi.exclusions (study_id, unit_id, rule) values ('{id.value}', 'u1', 'late')"
    corrupted ctx "admittedNotExcluded" id (·.admittedNotExcluded)
  if let some id ← fresh ctx "selectionRecorded" Scripts.ratioSpec then
    exec ctx "corrupt: selectionRecorded" (rawEnrollment id 0 "x" 0 false "null" "null" "null")
    corrupted ctx "selectionRecorded" id (·.selectionRecorded)
  if let some id ← fresh ctx "armsFromTickets" Scripts.scoredSpec then
    exec ctx "corrupt: armsFromTickets"
      (rawEnrollment id 0 "x" (2 ^ 53 - 1) true "'candidate'" "1" "4")
    corrupted ctx "armsFromTickets" id (·.armsFromTickets)
  if let some id ← fresh ctx "propensitiesOnGrid" Scripts.scoredSpec then
    exec ctx "corrupt: propensitiesOnGrid" (rawEnrollment id 0 "x" 0 true "'candidate'" "1" "3")
    corrupted ctx "propensitiesOnGrid" id (·.propensitiesOnGrid)
  if let some id ← fresh ctx "propensitiesWithinFloor" Scripts.assignedSpec then
    exec ctx "corrupt: propensitiesWithinFloor"
      (rawEnrollment id 0 "x" 0 true "'candidate'" "1" "9007199254740992")
    corrupted ctx "propensitiesWithinFloor" id (·.propensitiesWithinFloor)
  if let some id ← fresh ctx "fixed propensity" Scripts.pairedAllocationSpec then
    exec ctx "corrupt: fixed propensity" (rawEnrollment id 0 "x" 0 true "'candidate'" "1" "4")
    agree ctx "fixed propensity on the ticket grid" id (·.propensitiesOnGrid) true
    corrupted ctx "fixed propensity differs from the registered half" id (·.propensitiesWithinFloor)
  if let some id ← fresh ctx "scoresBounded" Scripts.scoredSpec then
    let some _ ← pgOnly ctx "corrupt: scoresBounded: unit"
        (Runtime.enroll id (Scripts.unit "u1") Scripts.plain) | pure ()
    exec ctx "corrupt: scoresBounded"
      s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id.value}', 'u1', null, 5, 1, false)"
    corrupted ctx "scoresBounded" id (·.scoresBounded)
  if let some id ← fresh ctx "admissionsScored" Scripts.scoredSpec then
    let some _ ← pgOnly ctx "corrupt: admissionsScored: unit"
        (Runtime.enroll id (Scripts.unit "u1") Scripts.plain) | pure ()
    exec ctx "corrupt: admissionsScored"
      s!"insert into savi.admissions (study_id, position, unit_id) values ('{id.value}', 0, 'u1')"
    corrupted ctx "admissionsScored" id (·.admissionsScored)
    corrupted ctx "inputsComplete without scores" id (·.inputsComplete)
  if let some id ← fresh ctx "inputsComplete" Scripts.assignedSpec then
    exec ctx "corrupt: inputsComplete: enrollment"
      (rawEnrollment id 0 "x" 0 true "null" "null" "null")
    exec ctx "corrupt: inputsComplete: score"
      s!"insert into savi.scores (study_id, unit_id, arm, value_numerator, value_denominator, clipped) values ('{id.value}', 'x', null, 1, 1, false)"
    exec ctx "corrupt: inputsComplete: admission"
      s!"insert into savi.admissions (study_id, position, unit_id) values ('{id.value}', 0, 'x')"
    corrupted ctx "inputsComplete" id (·.inputsComplete)
    match ← (check ctx.conn id).run with
    | .ok r => assertTrue ctx "corrupt: inputsComplete: admissionsScored passes" r.admissionsScored
    | .error e => fail ctx s!"corrupt: inputsComplete: check failed with {repr e}"
  if let some id ← fresh ctx "evaluationsSound" Scripts.scoredSpec then
    exec ctx "corrupt: evaluationsSound: evaluation"
      s!"insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values ('11111111-1111-4111-8111-111111111111', '{id.value}', 0, {bytea (digest [])}, 5, 1, 'continue', {bytea runtimeDigest}, now())"
    exec ctx "corrupt: evaluationsSound: components"
      "insert into savi.evaluation_components (evaluation_id, component, wealth_numerator, wealth_denominator) values ('11111111-1111-4111-8111-111111111111', 0, 1, 1), ('11111111-1111-4111-8111-111111111111', 1, 1, 1)"
    corrupted ctx "evaluationsSound" id (·.evaluationsSound)
  if let some id ← fresh ctx "evaluationsDecided" Scripts.scoredSpec then
    exec ctx "corrupt: evaluationsDecided: evaluation"
      s!"insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values ('22222222-2222-4222-8222-222222222222', '{id.value}', 0, {bytea (digest [])}, 1, 1, 'reject_null', {bytea runtimeDigest}, now())"
    exec ctx "corrupt: evaluationsDecided: components"
      "insert into savi.evaluation_components (evaluation_id, component, wealth_numerator, wealth_denominator) values ('22222222-2222-4222-8222-222222222222', 0, 1, 1), ('22222222-2222-4222-8222-222222222222', 1, 1, 1)"
    corrupted ctx "evaluationsDecided" id (·.evaluationsDecided)
    match ← (check ctx.conn id).run with
    | .ok r => assertTrue ctx "corrupt: evaluationsDecided: evaluationsSound passes" r.evaluationsSound
    | .error e => fail ctx s!"corrupt: evaluationsDecided: check failed with {repr e}"
  let digestless : StudyId := ⟨"33333333-3333-4333-8333-333333333333"⟩
  exec ctx "corrupt: specificationDigestsRecorded: study"
    s!"insert into savi.studies (id, specification, specification_digest, score_digest, status, terminal_evaluation, registered_at) values ('{digestless.value}', '{Json.specToText Scripts.scoredSpec}', {zeros}, {zeros}, 'active', null, now())"
  corrupted ctx "specificationDigestsRecorded" digestless (·.specificationDigestsRecorded)
  let valued : StudyId := ⟨"44444444-4444-4444-8444-444444444444"⟩
  exec ctx "corrupt: valuationFixed: study"
    s!"insert into savi.studies (id, specification, specification_digest, score_digest, status, terminal_evaluation, registered_at) values ('{valued.value}', '{Json.specToText Scripts.scoredSpec}', {bytea (specificationDigest Scripts.scoredSpec)}, {bytea Scripts.digest1}, 'active', null, now())"
  corrupted ctx "valuationFixed" valued (·.valuationFixed)
  match ← (check ctx.conn valued).run with
  | .ok r =>
    assertTrue ctx "corrupt: valuationFixed: specificationDigestsRecorded passes"
      r.specificationDigestsRecorded
  | .error e => fail ctx s!"corrupt: valuationFixed: check failed with {repr e}"
  exec ctx "corrupt: evaluationsAbsorbing: evaluation"
    s!"insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision, runtime_digest, evaluated_at) values ('55555555-5555-4555-8555-555555555555', '{scored.out.id.value}', 4, {zeros}, 1, 1, 'continue', {bytea runtimeDigest}, now())"
  corrupted ctx "evaluationsAbsorbing" scored.out.id (·.evaluationsAbsorbing)
  if let some id ← fresh ctx "evaluationsAbsorbing on vetoed rows" Scripts.conditionsSpec then
    exec ctx "corrupt: evaluationsAbsorbing on vetoed rows: evaluations"
      (rawVetoed id "66666666-6666-4666-8666-666666666666" 0 ++ ", " ++
        rawVetoedRow id "77777777-7777-4777-8777-777777777777" 1)
    exec ctx "corrupt: evaluationsAbsorbing on vetoed rows: verdicts"
      (rawVerdicts "66666666-6666-4666-8666-666666666666" [("a2", false), ("C1", true), ("a-2", true)] ++
        ", " ++ rawVerdictRows "77777777-7777-4777-8777-777777777777"
          [("a2", true), ("C1", true), ("a-2", false)])
    corrupted ctx "evaluationsAbsorbing on vetoed rows" id (·.evaluationsAbsorbing)
  if let some id ← fresh ctx "evaluationsAbsorbing on vetoed rows alike" Scripts.conditionsSpec then
    exec ctx "corrupt: evaluationsAbsorbing on vetoed rows alike: evaluations"
      (rawVetoed id "88888888-8888-4888-8888-888888888888" 0 ++ ", " ++
        rawVetoedRow id "99999999-9999-4999-8999-999999999999" 1)
    exec ctx "corrupt: evaluationsAbsorbing on vetoed rows alike: verdicts"
      (rawVerdicts "88888888-8888-4888-8888-888888888888" [("a2", false), ("C1", true), ("a-2", true)] ++
        ", " ++ rawVerdictRows "99999999-9999-4999-8999-999999999999"
          [("a2", false), ("C1", true), ("a-2", true)])
    agree ctx "evaluationsAbsorbing on vetoed rows alike" id (·.evaluationsAbsorbing) true
  if let some (id, e) ← pgOnly ctx "corrupt: evaluationsAbsorbing after a veto: study"
      (Scripts.veto (Postgres Rat)) then
    exec ctx "corrupt: evaluationsAbsorbing after a veto: evaluation"
      (rawVetoed id "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa" 3)
    exec ctx "corrupt: evaluationsAbsorbing after a veto: verdicts"
      (rawVerdicts "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa" [("c1", true)])
    agree ctx "evaluationsAbsorbing after a veto" id (·.evaluationsAbsorbing) true
    match ← (transaction ctx.conn true fun session => load session id).run with
    | .ok st =>
      assertEq ctx "corrupt: evaluationsAbsorbing after a veto: the terminal names are repeated"
        ((st.evaluations id).map (·.decision)) [e.decision, e.decision]
    | .error err => fail ctx s!"corrupt: evaluationsAbsorbing after a veto: load failed with {repr err}"
  exec ctx "corrupt: budgetsNonneg: budget"
    "insert into savi.error_budgets (id, bound_numerator, bound_denominator) values ('negative', -1, 1)"
  corrupted ctx "budgetsNonneg" scored.out.id (·.budgetsNonneg)

/-- Connects, replays the migrations and attaches. -/
def connect (config : Pg.ConnectConfig) (migrations : Array String) (tickets : IO.Ref (List Nat × Nat))
    (failures : IO.Ref (Array String)) : Async Ctx := do
  let raw ← Pg.connect config
  for path in migrations do
    let sql ← IO.FS.readFile path
    match ← raw.exec sql with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"migration {path}: {repr e}")
  match ← (attach raw).run with
  | .ok conn => pure ⟨conn, tickets, failures⟩
  | .error e => throw (IO.userError s!"attach: {repr e}")

/-- Hold a lock until both registering backends are waiting for it, then
check for one success and one refusal and return the successful identity. -/
private def concurrentRegistrations (ctx : Ctx) (config : Pg.ConnectConfig) (name : String)
    (spec : StudySpec) (firstSeed secondSeed : Nat) (expected : Savi.Error)
    (lock : Session → DbM Unit) : Async (Option StudyId) := do
  let first ← connect config #[] (← IO.mkRef ([], firstSeed)) ctx.failures
  let second ← connect config #[] (← IO.mkRef ([], secondSeed)) ctx.failures
  try
    for writer in [first, second] do
      exec writer s!"{name}: session defaults"
        "set default_transaction_isolation = 'repeatable read'; set application_name = 'savi-registration-test'"
    let registrations ← (transaction ctx.conn false fun monitor => do
      lock monitor
      let register := (Runtime.register spec : Postgres Rat StudyId)
      let a ← Async.toIO (register.run (first.env Scripts.host))
      let b ← Async.toIO (register.run (second.env Scripts.host))
      let mut waiting := false
      for _ in [:500] do
        match ← monitor.raw.exec
            "select 1 where 2 = (select count(distinct l.pid) from pg_locks l \
             join pg_stat_activity a on a.pid = l.pid where not l.granted \
             and a.datname = current_database() and a.application_name = 'savi-registration-test')" with
        | .error e => throw (.transaction "observe locks" e)
        | .ok tags => if tags == #["SELECT 1"] then
            waiting := true
            break
        sleep 10
      assertTrue ctx s!"{name}: both backends waited for the lock" waiting
      pure (a, b)).run
    match registrations with
    | .error e => fail ctx s!"{name}: locking failed with {repr e}"; return none
    | .ok (a, b) =>
      match ← await a, ← await b with
      | .ok id, .error (.refused e) | .error (.refused e), .ok id =>
        assertEq ctx s!"{name}: refusal" e expected
        return some id
      | x, y =>
        fail ctx s!"{name}: expected one registration and one refusal, got {repr x}, {repr y}"
        return none
  finally
    first.conn.close
    second.conn.close

/-- Two registrations compete for an account with room for one charge.
At the account lock both would already have taken their snapshots under
their session default of repeatable read. -/
def concurrentBudgetSection (ctx : Ctx) (config : Pg.ConnectConfig) : Async Unit := do
  let account : AccountId := ⟨"concurrent"⟩
  let spec := { Scripts.budgetSpec with budgetAccount := some account }
  match ← (createBudget ctx.conn ⟨account, spec.alpha⟩).run with
  | .error e => fail ctx s!"concurrent budget: create failed with {repr e}"; return
  | .ok () => pure ()
  let some id ← concurrentRegistrations ctx config "concurrent budget" spec (2 ^ 40) (2 ^ 41)
      .budgetExceeded (fun monitor => do
        let _ ← DbM.query (LockBudget.run monitor { id := account.value })) | return
  match ← (transaction ctx.conn true fun session => loadAccount session (some account)).run with
  | .ok st =>
    assertEq ctx "concurrent budget: only the successful study was charged"
      (st.errorBudgetCharges.map (·.study)) [id]
    assertEq ctx "concurrent budget: exact spend" (st.charged account) spec.alpha
  | .error e => fail ctx s!"concurrent budget: load failed with {repr e}"

/-- Identical ticket streams draw the same study identity. A SHARE lock
permits both lookups to see no row and blocks both inserts. -/
def concurrentStudySection (ctx : Ctx) (config : Pg.ConnectConfig) : Async Unit := do
  let seed := 2 ^ 42
  let some id ← concurrentRegistrations ctx config "concurrent study" Scripts.scoredSpec seed seed
      .duplicateStudy (fun monitor => do
        match ← monitor.raw.exec "lock table savi.studies in share mode" with
        | .error e => throw (.transaction "lock studies" e)
        | .ok _ => pure ()) | return
  let some view ← pgOnly ctx "concurrent study: reload" (Runtime.read id) | return
  assertEq ctx "concurrent study: stored specification" view.study.specification Scripts.scoredSpec

/-- Overlapping operations share ownership from begin through cleanup.
The first writer pauses after its insert; converting each competitor to a
task runs its synchronous prefix, queuing its ownership request before the
first writer is released. Refusal and exception rollbacks cannot erase the
first writer's acknowledged insert, and later writes and reads still run. -/
def ownershipSection (ctx : Ctx) : Async Unit := do
  let some id ← pgOnly ctx "ownership: register" (Runtime.register Scripts.scoredSpec) | pure ()
  let env := ctx.env Scripts.host
  let inserted : IO.Promise Unit ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let first ← Async.toIO <| (transaction ctx.conn false fun session => do
    let _ ← DbM.query (InsertErrorBudget.run session (budgetParams ⟨⟨"ownership-commit"⟩, 1⟩))
    inserted.resolve ()
    await release).run
  await inserted
  let refusedTask ← Async.toIO <| (transaction ctx.conn false fun session => do
    let _ ← DbM.query (InsertErrorBudget.run session (budgetParams ⟨⟨"ownership-refusal"⟩, 1⟩))
    throw (.refused .unknownStudy) : DbM Unit).run
  let exceptionTask ← Async.toIO do
    try
      let _ ← (transaction ctx.conn false fun session => do
        let _ ← DbM.query (InsertErrorBudget.run session (budgetParams ⟨⟨"ownership-exception"⟩, 1⟩))
        monadLift (throw (IO.userError "ownership exception") : Async Unit)).run
      pure false
    catch e => pure (e.toString == "ownership exception")
  let budgetTask ← Async.toIO <| (createBudget ctx.conn ⟨⟨"ownership-after"⟩, 1⟩).run
  let enrollTask ← Async.toIO <| (Runtime.enroll id (Scripts.unit "owned") Scripts.plain :
    Postgres Rat Enrollment).run env
  let reportTask ← Async.toIO <| (check ctx.conn id).run
  let sqlTask ← Async.toIO <| (checkSql ctx.conn id).run
  assertTrue ctx "ownership: refusal waits for the active transaction" (!(← IO.hasFinished refusedTask))
  assertTrue ctx "ownership: exception waits for the active transaction" (!(← IO.hasFinished exceptionTask))
  assertTrue ctx "ownership: budget waits for the active transaction" (!(← IO.hasFinished budgetTask))
  assertTrue ctx "ownership: runtime waits for the active transaction" (!(← IO.hasFinished enrollTask))
  assertTrue ctx "ownership: check waits for the active transaction" (!(← IO.hasFinished reportTask))
  assertTrue ctx "ownership: checkSql waits for the active transaction" (!(← IO.hasFinished sqlTask))
  release.resolve ()
  match ← await first with
  | .ok () => pure ()
  | .error e => fail ctx s!"ownership: first writer failed with {repr e}"
  match ← await refusedTask with
  | .error e => assertEq ctx "ownership: refusal preserved" e.refused? (some .unknownStudy)
  | .ok () => fail ctx "ownership: refusing transaction succeeded"
  assertTrue ctx "ownership: exception preserved" (← await exceptionTask)
  match ← await budgetTask with
  | .ok () => pure ()
  | .error e => fail ctx s!"ownership: write after cleanup failed with {repr e}"
  match ← await enrollTask with
  | .ok e => assertEq ctx "ownership: runtime enrollment" e.unit (Scripts.unit "owned")
  | .error e => fail ctx s!"ownership: runtime write failed with {repr e}"
  match ← (Runtime.read id : Postgres Rat StudyView).run env with
  | .ok view =>
    assertEq ctx "ownership: same environment reads its write"
      (view.enrollments.map (·.unit)) [Scripts.unit "owned"]
  | .error e => fail ctx s!"ownership: runtime read failed with {repr e}"
  match ← await reportTask, ← await sqlTask with
  | .ok lean, .ok sql =>
    assertTrue ctx "ownership: loaded predicates hold" lean.all
    assertEq ctx "ownership: shipped queries agree" sql lean
  | .error e, _ => fail ctx s!"ownership: check failed with {repr e}"
  | _, .error e => fail ctx s!"ownership: checkSql failed with {repr e}"
  for (name, present) in [("ownership-commit", true), ("ownership-refusal", false),
      ("ownership-exception", false), ("ownership-after", true)] do
    match ← (ctx.conn.withSession fun session =>
        DbM.query (SelectBudget.run session { id := name })).run with
    | .ok row => assertEq ctx s!"ownership: persisted {name}" row.isSome present
    | .error e => fail ctx s!"ownership: reading {name} failed with {repr e}"

/-- A deferred foreign key rejects COMMIT after the body succeeds. The
transaction reports the commit failure, discards its insert and temporary
tables, and releases the connection for another managed write and read. -/
def commitFailureSection (ctx : Ctx) : Async Unit := do
  let result ← (transaction ctx.conn false fun session => do
    match ← session.raw.exec
        "create temporary table savi_commit_parent (id integer primary key); \
         create temporary table savi_commit_child (parent_id integer references savi_commit_parent (id) deferrable initially deferred); \
         insert into savi_commit_child (parent_id) values (1)" with
    | .ok _ => pure ()
    | .error e => throw (.transaction "body" e)
    let _ ← DbM.query (InsertErrorBudget.run session
      (budgetParams ⟨⟨"commit-failed"⟩, 1⟩))).run
  match result with
  | .error (.transaction stage e) =>
    assertEq ctx "commit failure: stage" stage "commit"
    assertEq ctx "commit failure: deferred foreign key" e.sqlState? (some "23503")
  | .error e => fail ctx s!"commit failure: unexpected failure {repr e}"
  | .ok () => fail ctx "commit failure: transaction succeeded"
  let swallowed ← (transaction ctx.conn false fun session => do
    let _ ← DbM.query (InsertErrorBudget.run session
      (budgetParams ⟨⟨"commit-swallowed"⟩, 1⟩))
    match ← session.raw.exec "select 1 / 0" with
    | .error e => assertEq ctx "swallowed error: division by zero" e.sqlState? (some "22012")
    | .ok _ => fail ctx "swallowed error: division by zero succeeded").run
  match swallowed with
  | .error (.transaction "commit" _) => pure ()
  | other => fail ctx s!"swallowed error: expected a commit failure, got {repr other}"
  match ← (createBudget ctx.conn ⟨⟨"commit-recovered"⟩, 1⟩).run with
  | .ok () => pure ()
  | .error e => fail ctx s!"commit failure: later managed write failed with {repr e}"
  for (name, present) in [("commit-failed", false), ("commit-swallowed", false), ("commit-recovered", true)] do
    match ← (transaction ctx.conn true fun session =>
        DbM.query (SelectBudget.run session { id := name })).run with
    | .ok row => assertEq ctx s!"commit failure: persisted {name}" row.isSome present
    | .error e => fail ctx s!"commit failure: later managed read failed with {repr e}"

/-- Natural admission limits beyond the bigint range survive persistence;
the shipped decision query agrees with the exact predicate at prefix zero. -/
def largeLimitsSection (ctx : Ctx) : Async Unit := do
  for minimum in [1, 2 ^ 63] do
    let spec := { Scripts.scoredSpec with minAdmitted := minimum, maxAdmitted := 2 ^ 63 }
    let name := s!"large admission limits: minimum {minimum}"
    let some ((id, e), st) ← both ctx name Scripts.host (Store.initial [])
        (do let id ← Runtime.register spec
            let e ← Runtime.evaluate id Scripts.holds
            pure (id, e))
        (do let id ← Runtime.register spec
            let e ← Runtime.evaluate id Scripts.holds
            pure (id, e)) | continue
    assertEq ctx s!"{name}: prefix zero" e.prefixLength 0
    assertEq ctx s!"{name}: continues" e.decision .continue
    reports ctx name st id

/-- A full-width numerator with every base-10000 group nonzero survives
the managed write and read. The next integer is refused before insertion. -/
def numericLimitSection (ctx : Ctx) : Async Unit := do
  let firstOversized := 10000 ^ Codec.maxNumericGroups
  let largest : ErrorBudget := ⟨⟨"numeric-limit"⟩, ((firstOversized - 1 : Nat) : Rat)⟩
  let oversized : ErrorBudget := ⟨⟨"beyond-numeric-limit"⟩, (firstOversized : Rat)⟩
  match ← (createBudget ctx.conn largest).run with
  | .ok () => pure ()
  | .error e => fail ctx s!"numeric limit: creating the full-width budget failed with {repr e}"
  match ← (createBudget ctx.conn oversized).run with
  | .error (.corrupt "error_budgets" "bound_numerator" _) => pure ()
  | other => fail ctx s!"numeric limit: expected an oversized numerator refusal, got {repr other}"
  match ← (transaction ctx.conn true loadBudgets).run with
  | .ok budgets =>
    assertTrue ctx "numeric limit: all 32768 groups read back exactly" (budgets.contains largest)
    assertTrue ctx "numeric limit: oversized account absent" !(budgets.any (·.id == oversized.id))
  | .error e => fail ctx s!"numeric limit: reading budgets failed with {repr e}"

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
  let ctx ← connect config options.migrations tickets failures
  concurrentBudgetSection ctx config
  concurrentStudySection ctx config
  ownershipSection ctx
  commitFailureSection ctx
  largeLimitsSection ctx
  uppercaseSection ctx
  decisionAuditSection ctx
  fixedGridAuditSection ctx
  orderSection ctx
  specificationScaleSection ctx
  vetoNamesAuditSection ctx
  let scored ← scoredSection ctx
  designSections ctx
  conditionsSection ctx
  refusalSections ctx
  evaluationIdentitySection ctx
  budgetBoundsSection ctx
  budgetSection ctx
  let direct ← directSection ctx
  ctx.conn.close
  let ctx ← connect config #[] tickets failures
  if let some direct := direct then
    freshSection ctx direct
  if let some scored := scored then
    databaseSection ctx scored
    corruptionSection ctx scored
  numericLimitSection ctx
  ctx.conn.close
  let fs ← failures.get
  if fs.isEmpty then
    IO.println "PASS lean-savi live test"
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
        IO.eprintln s!"FAIL lean-savi live test: {e}"
        pure 1

end Savi.Store.LiveRunner

def main (args : List String) : IO UInt32 := Savi.Store.LiveRunner.main args
