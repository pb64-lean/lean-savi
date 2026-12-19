import Savi.Runtime.Canonical
import Savi.Runtime.Digest
import Savi.Runtime.Store
import Savi.Runtime.Evaluate
import Savi.Runtime.Ops
import Savi.Runtime.Checks
import Savi.Runtime.Invariant
import Savi.Runtime.Preservation
import Savi.Runtime.InMemory

/-!
Tests of the runtime layer on exact rationals: the in-memory runtime driven
through a complete study for each design under a deterministic ticket source,
with the evidence compared to hand-computed rationals; every refusal; the
cache path, on which a second evaluation continues from the stored row and a
resumption equals the evaluation, with the continued branch told from a
rebuild; the repetition of a terminal decision; which designs record an arm;
a predictable stake rule bound at registration; the error budget charge and
its refusal; the run-checkable predicates on every resulting store, one
hand-built store per predicate on which it is `false` and one on which
`evaluationsDecided` excludes the rows repeating a terminal decision; a
resumption before any evaluation is stored; and the digest primitive against
a fixed SHA-256 vector. Every failure is printed and the process exits
nonzero.
-/

open Savi

/- Repeating even an identical study or charge violates the invariant.
Evaluation identities are unique across studies, and a second identity
cannot be used to repeat a study's prefix length. -/
example (st : Store) (s : Study) : ¬ Store.Invariant { st with studies := [s, s] } := by
  intro h
  exact (List.nodup_cons.mp h.studiesDistinct).1 List.mem_cons_self

example (st : Store) (c : ErrorBudgetCharge) :
    ¬ Store.Invariant { st with errorBudgetCharges := [c, c] } := by
  intro h
  exact (List.nodup_cons.mp h.chargesDistinct).1 List.mem_cons_self

example (st : Store) (id id' : StudyId) (e : Evaluation) :
    ¬ Store.Invariant { st with evaluationRows := [(id, e), (id', e)] } := by
  intro h
  exact (List.nodup_cons.mp h.evaluationIdsDistinct).1 List.mem_cons_self

example (st : Store) (id : StudyId) (e : Evaluation) (uid : EvaluationId) :
    ¬ Store.Invariant { st with evaluationRows := [(id, e), (id, { e with id := uid })] } := by
  intro h
  have hd := h.evaluationsDistinct id
  simp [Store.evaluations, Store.rowsOf] at hd

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

/-- The ticket source of the tests: scripted values first, then a counter. -/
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

/-- Runs a program under a host from a store. The counter starts beyond the
tickets any earlier run from a smaller store drew, so that identities drawn
from it are new. -/
def runWith {α : Type} (host : Host Rat) (st : Store) (x : Run α) : Except Error (α × Store) :=
  (InMemory.run x host st).run'
    ([], 1000 * (st.studies.length + st.enrollmentRows.length + st.evaluationRows.length + 1))

/-- Scripts the next tickets drawn. -/
def script (tickets : List Nat) : Run Unit :=
  monadLift (modify (fun (p : List Nat × Nat) => (tickets, p.2)) : Tickets Unit)

/-- The all-zero digest. -/
def digest0 : Digest := ⟨ByteArray.mk (Array.replicate 32 0), rfl⟩

/-- The all-one digest. -/
def digest1 : Digest := ⟨ByteArray.mk (Array.replicate 32 1), rfl⟩

/-- A stake rule that halves the stake at every step: `1 / 2^(n + 1)` at
step `n`. -/
def halving (q : List Input) : Stake :=
  let value : Rat := 1 / 2 ^ (q.length + 1)
  have bounds := StakePolicy.mem_components (policy := .constantGrid [q.length + 1])
    (stake := value) List.mem_cons_self
  ⟨value, Rat.le_of_lt bounds.1, bounds.2⟩

/-- The host of the tests: outcomes are their own scores, the enrollment
rule `late` excludes a unit whose data says so, the baseline rule `negative`
excludes a negative baseline score, and the stake rule `halving` is
supplied under `digest1`. -/
def host : Host Rat where
  valuation :=
    { digest := digest0
      value := fun x => x
      excludeAtEnrollment := fun d => if d.attributes.contains ("late", "yes") then some "late" else none
      excludeByBaseline := fun b => if b < 0 then some "negative" else none }
  stakeRule := some ⟨digest1, [halving]⟩

/-- A valid specification of the scored design with two stake components,
`1` and `1 / 2`, bound `2`, threshold `2`, window `[2, 3]`. -/
def scoredSpec : StudySpec where
  design := .scored
  bound := 2
  margin := 0
  alpha := 1 / 2
  minAdmitted := 2
  maxAdmitted := 3
  stakes := .constantGrid [0, 1]
  selection := .all
  allocation := none
  exclusions := [⟨"late", .enrollment⟩, ⟨"negative", .baselineOutcome⟩]
  conditions := [⟨"c1", "the first condition"⟩]
  scoreDigest := digest0
  budgetAccount := none

def directSpec : StudySpec := { scoredSpec with design := .direct, bound := 0 }

def pairedSpec : StudySpec := { scoredSpec with design := .paired }

def assignedSpec : StudySpec :=
  { scoredSpec with design := .assigned, allocation := some (.adaptive (1 / 10)),
                    stakes := .constantGrid [0] }

def predictableSpec : StudySpec := { scoredSpec with stakes := .predictable "halving" digest1 }

/-- The unit with the given text identity. -/
def unit (s : String) : UnitId := ⟨s⟩

/-- Enrollment data with no attributes. -/
def plain : EnrollmentData := ⟨[]⟩

/-- Enrollment data the `late` rule excludes. -/
def late : EnrollmentData := ⟨[("late", "yes")]⟩

/-- A verdict that the condition `c1` holds. -/
def holds : List Verdict := [⟨"c1", true, digest0⟩]

/-- A verdict that the condition `c1` fails. -/
def fails : List Verdict := [⟨"c1", false, digest0⟩]

/-- Enrolls, scores and admits a unit without an arm, returning the
admission result. -/
def admitScored (id : StudyId) (u : String) (value : Rat) : Run (Option String) := do
  let _ ← Runtime.enroll id (unit u) plain
  Runtime.score id (unit u) none value
  Runtime.admit id (unit u)

/-- The error of a failed run, if it failed. -/
def failure {α : Type} : Except Error (α × Store) → Option Error
  | .ok _ => none
  | .error e => some e

/-- Checks every run-checkable predicate on a store for every registered
study. -/
def checkPredicates (name : String) (st : Store) : Check Unit := do
  check s!"{name}: budgetsDistinct" (budgetsDistinct st)
  check s!"{name}: budgetsNonneg" (budgetsNonneg st)
  for s in st.studies do
    check s!"{name}: enrollmentsDense" (enrollmentsDense st s.id)
    check s!"{name}: admissionsScored" (admissionsScored st s)
    check s!"{name}: valuationFixed" (valuationFixed st s)
    check s!"{name}: admissionsDense" (admissionsDense st s.id)
    check s!"{name}: armsFromTickets" (armsFromTickets st s.id)
    check s!"{name}: propensitiesWithinFloor" (propensitiesWithinFloor st s)
    check s!"{name}: propensitiesOnGrid" (propensitiesOnGrid st s.id)
    check s!"{name}: selectionRecorded" (selectionRecorded st s)
    check s!"{name}: inputsComplete" (inputsComplete st s)
    check s!"{name}: admittedNotExcluded" (admittedNotExcluded st s.id)
    check s!"{name}: evaluationsAbsorbing" (evaluationsAbsorbing st s.id)
    check s!"{name}: evaluationsSound" (evaluationsSound st s)
    check s!"{name}: specificationDigestsRecorded" (specificationDigestsRecorded st s.id)
    check s!"{name}: evaluationsDecided" (evaluationsDecided st s)
    check s!"{name}: scoresBounded" (scoresBounded st s)
    check s!"{name}: chargesComplete" (chargesComplete st s)

/-- A scored study: two units with clipped scores `2` and `1` reach the
threshold at the registered minimum. Component wealths after `[2, 1]` at
stakes `1` and `1 / 2` are `2 · 3/2 = 3` and `3/2 · 5/4 = 15/8`, the evidence
`39/16`. -/
def scoredTests : Check Unit := do
  let program : Run (StudyId × Evaluation × Evaluation × Evaluation × Evaluation × Evaluation ×
      Evaluation × StudyView) := do
    let id ← Runtime.register scoredSpec
    let r1 ← admitScored id "u1" 5
    let e1 ← Runtime.evaluate id holds
    let resumed1 ← Runtime.resume id
    let r2 ← admitScored id "u2" 1
    let resumed2 ← Runtime.resume id
    let e2 ← Runtime.evaluate id holds
    let r3 ← admitScored id "u3" (-1)
    let e3 ← Runtime.evaluate id fails
    let resumed3 ← Runtime.resume id
    let view ← Runtime.read id
    if r1.isSome || r2.isSome || r3.isSome then throw .alreadyAdmitted
    pure (id, e1, resumed1, resumed2, e2, e3, resumed3, view)
  match runWith host (Store.initial []) program with
  | .error e => check s!"scored: run failed with {repr e}" false
  | .ok ((id, e1, resumed1, resumed2, e2, e3, resumed3, view), st) =>
    checkEq "scored: first components" e1.components [2, 3 / 2]
    checkEq "scored: first evidence" e1.evidence (7 / 4)
    checkEq "scored: first prefix length" e1.prefixLength 1
    checkEq "scored: first decision" e1.decision .continue
    checkEq "scored: first prefix digest" e1.prefixDigest (digest [.scored 2])
    checkEq "scored: resume equals the stored evaluation" resumed1 e1
    checkEq "scored: resume after an admission continues" resumed2.components [3, 15 / 8]
    checkEq "scored: resume after an admission has the new prefix length" resumed2.prefixLength 2
    checkEq "scored: resume after an admission is not stored" (st.evaluation resumed2.id) none
    checkEq "scored: resume after an admission decides nothing" resumed2.decision .continue
    checkEq "scored: resume after an admission keeps the verdicts" resumed2.verdicts holds
    checkEq "scored: second components" e2.components [3, 15 / 8]
    checkEq "scored: second evidence" e2.evidence (39 / 16)
    checkEq "scored: second evidence is the fold"
      e2.evidence (scoredSpec.evidence scoredSpec.stakes.components [.scored 2, .scored 1])
    checkEq "scored: second components are the fold" e2.components
      (scoredSpec.evaluate scoredSpec.stakes.rules [.scored 2, .scored 1])
    checkEq "scored: second decision" e2.decision .rejectNull
    checkEq "scored: third repeats the terminal decision" e3.decision .rejectNull
    checkEq "scored: third prefix length" e3.prefixLength 3
    checkEq "scored: third components" e3.components [3 / 2, 45 / 32]
    checkEq "scored: third verdicts stored verbatim" e3.verdicts fails
    checkEq "scored: resume after the terminal decision" resumed3 e3
    checkEq "scored: study terminal" view.study.status .terminal
    checkEq "scored: terminal evaluation" view.study.terminalEvaluation (some e2.id)
    checkEq "scored: enrollments" (view.enrollments.map (·.ordinal)) [0, 1, 2]
    checkEq "scored: clipped score stored" (view.scores.map (·.value)) [2, 1, -1]
    checkEq "scored: clipped flag" (view.scores.map (·.clipped)) [true, false, false]
    checkEq "scored: admissions" (view.admissions.map (·.position)) [0, 1, 2]
    checkEq "scored: evaluations" view.evaluations.length 3
    checkEq "scored: verdicts relation" (st.verdicts e2.id) holds
    checkEq "scored: components relation" (st.evaluationComponents e2.id) [(0, 3), (1, 15 / 8)]
    checkEq "scored: runtime digest" e2.runtimeDigest runtimeDigest
    checkEq "scored: latest evaluation" (st.latestEvaluation id) (some e3)
    checkEq "scored: evaluate again at the terminal prefix"
      (failure (runWith host st (Runtime.evaluate id holds))) (some .alreadyEvaluated)
    checkEq "scored: verdicts mismatch"
      (failure (runWith host st (do let _ ← admitScored id "u4" 1; Runtime.evaluate id [])))
      (some .verdictsMismatch)
    checkEq "scored: duplicate verdict"
      (failure (runWith host st (do
        let _ ← admitScored id "u4" 1
        Runtime.evaluate id (holds ++ holds))))
      (some .verdictsMismatch)
    checkEq "scored: enrollment continues after the terminal decision"
      (failure (runWith host st (Runtime.enroll id (unit "u4") plain))) none
    checkEq "scored: identity is uuid text" id.value.length 36
    checkEq "scored: uuid version" id.value.toList[14]? (some '4')
    check "scored: uuid variant"
      (match id.value.toList[19]? with
        | some c => ['8', '9', 'a', 'b'].contains c
        | none => false)
    checkPredicates "scored" st

/-- A vetoed decision: the evidence reaches the threshold but the condition
fails. -/
def vetoTests : Check Unit := do
  let program : Run Evaluation := do
    let id ← Runtime.register scoredSpec
    let _ ← admitScored id "u1" 2
    let _ ← admitScored id "u2" 2
    Runtime.evaluate id fails
  match runWith host (Store.initial []) program with
  | .error e => check s!"veto: run failed with {repr e}" false
  | .ok (e, st) =>
    checkEq "veto: decision" e.decision (.vetoed ["c1"])
    checkEq "veto: evidence" e.evidence (25 / 8)
    checkPredicates "veto" st

/-- An exhausted study: three units below the threshold. -/
def exhaustedTests : Check Unit := do
  let program : Run (Evaluation × Evaluation) := do
    let id ← Runtime.register scoredSpec
    let _ ← admitScored id "u1" 0
    let _ ← admitScored id "u2" 0
    let e2 ← Runtime.evaluate id holds
    let _ ← admitScored id "u3" 0
    let e3 ← Runtime.evaluate id holds
    pure (e2, e3)
  match runWith host (Store.initial []) program with
  | .error e => check s!"exhausted: run failed with {repr e}" false
  | .ok ((e2, e3), st) =>
    checkEq "exhausted: continue below the maximum" e2.decision .continue
    checkEq "exhausted: evidence one" e2.evidence 1
    checkEq "exhausted: decision at the maximum" e3.decision .exhausted
    checkPredicates "exhausted" st

/-- A direct study: e-factors `3` and `1 / 2` give the evidence `3 / 2` in
every component; a negative e-factor is refused. -/
def directTests : Check Unit := do
  let program : Run (Evaluation × StudyView) := do
    let id ← Runtime.register directSpec
    let _ ← admitScored id "u1" 3
    let _ ← admitScored id "u2" (1 / 2)
    let e ← Runtime.evaluate id holds
    let view ← Runtime.read id
    pure (e, view)
  match runWith host (Store.initial []) program with
  | .error e => check s!"direct: run failed with {repr e}" false
  | .ok ((e, view), st) =>
    checkEq "direct: components" e.components [3 / 2, 3 / 2]
    checkEq "direct: evidence" e.evidence (3 / 2)
    checkEq "direct: decision" e.decision .continue
    checkEq "direct: values stored as is" (view.scores.map (·.value)) [3, 1 / 2]
    checkEq "direct: nothing clipped" (view.scores.map (·.clipped)) [false, false]
    checkPredicates "direct" st
  let negative : Run Unit := do
    let id ← Runtime.register directSpec
    let _ ← Runtime.enroll id (unit "u1") plain
    Runtime.score id (unit "u1") none (-1)
  checkEq "direct: negative e-factor" (failure (runWith host (Store.initial []) negative))
    (some .negativeEFactor)

/-- A paired study: scores of both arms per unit, the candidate score `3`
clipped to `2`, the baseline rule excluding a negative baseline, and the
enrollment rule excluding a unit whose data says `late`. After `[2, 1]` the
evidence is `39 / 16`. -/
def pairedTests : Check Unit := do
  let program : Run (Option String × Option String × Option String × Evaluation × StudyView) := do
    let id ← Runtime.register pairedSpec
    let _ ← Runtime.enroll id (unit "u1") plain
    Runtime.score id (unit "u1") (some .baseline) 0
    Runtime.score id (unit "u1") (some .candidate) 3
    let r1 ← Runtime.admit id (unit "u1")
    let _ ← Runtime.enroll id (unit "u2") plain
    Runtime.score id (unit "u2") (some .baseline) (-1)
    Runtime.score id (unit "u2") (some .candidate) 3
    let r2 ← Runtime.admit id (unit "u2")
    let _ ← Runtime.enroll id (unit "u3") late
    Runtime.score id (unit "u3") (some .baseline) 0
    Runtime.score id (unit "u3") (some .candidate) 1
    let r3 ← Runtime.admit id (unit "u3")
    let _ ← Runtime.enroll id (unit "u4") plain
    Runtime.score id (unit "u4") (some .baseline) 0
    Runtime.score id (unit "u4") (some .candidate) 1
    let _ ← Runtime.admit id (unit "u4")
    let e ← Runtime.evaluate id holds
    let view ← Runtime.read id
    pure (r1, r2, r3, e, view)
  match runWith host (Store.initial []) program with
  | .error e => check s!"paired: run failed with {repr e}" false
  | .ok ((r1, r2, r3, e, view), st) =>
    checkEq "paired: first admitted" r1 none
    checkEq "paired: second excluded by the baseline rule" r2 (some "negative")
    checkEq "paired: third excluded at enrollment" r3 (some "late")
    checkEq "paired: exclusions" (view.exclusions.map fun x => (x.unit.value, x.rule))
      [("u2", "negative"), ("u3", "late")]
    checkEq "paired: candidate score clipped" (view.scores.map (·.value)) [0, 2, -1, 2, 0, 1, 0, 1]
    checkEq "paired: clipped flags" (view.scores.map (·.clipped))
      [false, true, false, true, false, false, false, false]
    checkEq "paired: admissions" (view.admissions.map (·.unit.value)) ["u1", "u4"]
    checkEq "paired: inputs" (inputs st view.study) [.paired 2, .paired 1]
    checkEq "paired: components" e.components [3, 15 / 8]
    checkEq "paired: evidence" e.evidence (39 / 16)
    checkEq "paired: decision" e.decision .rejectNull
    checkEq "paired: excluded unit reported again"
      (match runWith host st (Runtime.admit view.study.id (unit "u2")) with
        | .ok (r, _) => r
        | .error _ => some "error")
      (some "negative")
    checkPredicates "paired" st

/-- An assigned study with an adaptive allocation of floor `1 / 10`: the
first unit enrolls at propensity `1 / 2` and a ticket of `0` draws the
candidate arm; the second enrolls at the propensity of the evidence `2`,
`k / 2^53` with `k` the count nearest to `2/3 · 2^53`, ties up, which is
`6004799503160661`, inside the floor, and a ticket of `2^53 - 1` draws the
baseline arm. With candidate score `2` at propensity `1 / 2` the weighted
score `4` is its whole range `4`, so the e-factor at stake `1` is `2`; the
baseline unit's clipped score `1` gives the weighted score `-1 / (1 - p)`,
half its range `2 / (1 - p)` in magnitude, so its e-factor at stake `1` is
`1 / 2` and the evidence after both is `1`. -/
def assignedTests : Check Unit := do
  let program : Run (Enrollment × Enrollment × Evaluation × Evaluation × StudyView) := do
    let id ← Runtime.register assignedSpec
    script [0]
    let en1 ← Runtime.enroll id (unit "u1") plain
    Runtime.score id (unit "u1") none 2
    let _ ← Runtime.admit id (unit "u1")
    let e1 ← Runtime.evaluate id holds
    script [2 ^ 53 - 1]
    let en2 ← Runtime.enroll id (unit "u2") plain
    Runtime.score id (unit "u2") none 1
    let _ ← Runtime.admit id (unit "u2")
    let e2 ← Runtime.evaluate id holds
    let view ← Runtime.read id
    pure (en1, en2, e1, e2, view)
  match runWith host (Store.initial []) program with
  | .error e => check s!"assigned: run failed with {repr e}" false
  | .ok ((en1, en2, e1, e2, view), st) =>
    checkEq "assigned: first propensity" en1.propensity (some (1 / 2))
    checkEq "assigned: first arm" en1.arm (some .candidate)
    checkEq "assigned: first ticket" en1.ticket.value 0
    checkEq "assigned: first evidence" e1.evidence 2
    let p : Rat := 6004799503160661 / 9007199254740992
    checkEq "assigned: second propensity" en2.propensity (some p)
    checkEq "assigned: second propensity is the allocation's" en2.propensity
      (some (propensity assignedSpec 2))
    checkEq "assigned: second arm" en2.arm (some .baseline)
    checkEq "assigned: second ticket" en2.ticket.value (2 ^ 53 - 1)
    checkEq "assigned: second components" e2.components [1]
    checkEq "assigned: second evidence" e2.evidence 1
    checkEq "assigned: inputs" (inputs st view.study)
      [.assigned .candidate (1 / 2) 2, .assigned .baseline p 1]
    checkEq "assigned: arm not allowed with a score"
      (failure (runWith host st (do
        let _ ← Runtime.enroll view.study.id (unit "u3") plain
        Runtime.score view.study.id (unit "u3") (some .candidate) 1)))
      (some .armNotAllowed)
    checkPredicates "assigned" st

/-- Only a comparative design records an arm: a scored study with an
allocation enrolls without an arm or a propensity, and a paired study with a
fixed allocation of `1 / 2` records both, a ticket of `0` drawing the
candidate arm. -/
def allocationTests : Check Unit := do
  let scoredAllocation : StudySpec := { scoredSpec with allocation := some (.fixed (1 / 2)) }
  let pairedAllocation : StudySpec := { pairedSpec with allocation := some (.fixed (1 / 2)) }
  let program : Run (Enrollment × Enrollment) := do
    let a ← Runtime.register scoredAllocation
    let en1 ← Runtime.enroll a (unit "u1") plain
    let b ← Runtime.register pairedAllocation
    script [0]
    let en2 ← Runtime.enroll b (unit "u1") plain
    pure (en1, en2)
  match runWith host (Store.initial []) program with
  | .error e => check s!"allocation: run failed with {repr e}" false
  | .ok ((en1, en2), st) =>
    checkEq "allocation: scored records no arm" en1.arm none
    checkEq "allocation: scored records no propensity" en1.propensity none
    checkEq "allocation: paired records the arm" en2.arm (some .candidate)
    checkEq "allocation: paired records the propensity" en2.propensity (some (1 / 2))
    checkPredicates "allocation" st

/-- A predictable stake rule bound at registration: under `halving` the
stakes are `1 / 2` then `1 / 4`, so scores `2, 2` give the wealth
`3/2 · 5/4 = 15/8`. -/
def predictableTests : Check Unit := do
  let program : Run Evaluation := do
    let id ← Runtime.register predictableSpec
    let _ ← admitScored id "u1" 2
    let _ ← admitScored id "u2" 2
    Runtime.evaluate id holds
  match runWith host (Store.initial []) program with
  | .error e => check s!"predictable: run failed with {repr e}" false
  | .ok (e, st) =>
    checkEq "predictable: components" e.components [15 / 8]
    checkEq "predictable: evidence" e.evidence (15 / 8)
    checkEq "predictable: components are the fold under the rule" e.components
      (predictableSpec.evaluate [fun pre => (halving pre).value] [.scored 2, .scored 2])
    checkPredicates "predictable" st
  checkEq "predictable: unbound digest refused"
    (failure (runWith host (Store.initial [])
      (Runtime.register { predictableSpec with stakes := .predictable "other" digest0 })))
    (some .stakeRuleMismatch)
  checkEq "predictable: no rule supplied refused"
    (failure (runWith { host with stakeRule := none } (Store.initial [])
      (Runtime.register predictableSpec)))
    (some .stakeRuleMismatch)
  checkEq "predictable: rule without a component refused"
    (failure (runWith { host with stakeRule := some ⟨digest1, []⟩ } (Store.initial [])
      (Runtime.register predictableSpec)))
    (some .stakeRuleMismatch)

/-- The error budget: an account of bound `1 / 10` takes two studies of
`alpha = 1 / 20` and refuses a third; an unknown account is refused. -/
def budgetTests : Check Unit := do
  let account : AccountId := ⟨"account"⟩
  let spec : StudySpec := { scoredSpec with alpha := 1 / 20, budgetAccount := some account }
  let budgets : List ErrorBudget := [⟨account, 1 / 10⟩]
  let two : Run (StudyId × StudyId) := do
    let a ← Runtime.register spec
    let b ← Runtime.register spec
    pure (a, b)
  match runWith host (Store.initial budgets) two with
  | .error e => check s!"budget: run failed with {repr e}" false
  | .ok ((a, b), st) =>
    checkEq "budget: charged" (st.charged account) (1 / 10)
    checkEq "budget: charges" (st.errorBudgetCharges.map (·.study)) [a, b]
    checkEq "budget: third refused" (failure (runWith host st (Runtime.register spec)))
      (some .budgetExceeded)
    checkPredicates "budget" st
  checkEq "budget: unknown account"
    (failure (runWith host (Store.initial budgets)
      (Runtime.register { spec with budgetAccount := some ⟨"other"⟩ })))
    (some .unknownAccount)

/-- The refusals of registration, enrollment, scoring, admission and
evaluation not exercised above. -/
def refusalTests : Check Unit := do
  let fresh := Store.initial []
  checkEq "refusal: invalid specification"
    (failure (runWith host fresh (Runtime.register { scoredSpec with alpha := 1 })))
    (some (.invalidSpecification "alpha must lie strictly between 0 and 1"))
  checkEq "refusal: invalid specification before unknown account"
    (failure (runWith host fresh
      (Runtime.register { scoredSpec with alpha := 1, budgetAccount := some ⟨"missing"⟩ })))
    (some (.invalidSpecification "alpha must lie strictly between 0 and 1"))
  checkEq "refusal: score digest mismatch"
    (failure (runWith host fresh (Runtime.register { scoredSpec with scoreDigest := digest1 })))
    (some .scoreDigestMismatch)
  checkEq "refusal: unknown study"
    (failure (runWith host fresh (Runtime.enroll ⟨"missing"⟩ (unit "u1") plain)))
    (some .unknownStudy)
  checkEq "refusal: unknown study read"
    (failure (runWith host fresh (Runtime.read ⟨"missing"⟩))) (some .unknownStudy)
  checkEq "refusal: unknown study resume"
    (failure (runWith host fresh (Runtime.resume ⟨"missing"⟩))) (some .unknownStudy)
  let ratioSpec : StudySpec := { scoredSpec with selection := .ratio (1 / 2) }
  let registered : Run StudyId := Runtime.register ratioSpec
  match runWith host fresh registered with
  | .error e => check s!"refusal: registration failed with {repr e}" false
  | .ok (id, st) =>
    let refused (name : String) (x : Run Unit) (expected : Error) : Check Unit :=
      checkEq s!"refusal: {name}" (failure (runWith host st x)) (some expected)
    refused "duplicate unit" (do
      let _ ← Runtime.enroll id (unit "u1") plain
      let _ ← Runtime.enroll id (unit "u1") plain) .duplicateUnit
    refused "not enrolled score" (Runtime.score id (unit "u1") none 1) .notEnrolled
    refused "not enrolled admit" (do let _ ← Runtime.admit id (unit "u1")) .notEnrolled
    refused "not selected score" (do
      script [2 ^ 52]
      let _ ← Runtime.enroll id (unit "u1") plain
      Runtime.score id (unit "u1") none 1) .notSelected
    refused "not selected admit" (do
      script [2 ^ 52]
      let _ ← Runtime.enroll id (unit "u1") plain
      let _ ← Runtime.admit id (unit "u1")) .notSelected
    refused "arm required" (do
      let pid ← Runtime.register pairedSpec
      let _ ← Runtime.enroll pid (unit "u1") plain
      Runtime.score pid (unit "u1") none 1) .armRequired
    refused "arm not allowed" (do
      script [0]
      let _ ← Runtime.enroll id (unit "u1") plain
      Runtime.score id (unit "u1") (some .baseline) 1) .armNotAllowed
    refused "already scored" (do
      script [0]
      let _ ← Runtime.enroll id (unit "u1") plain
      Runtime.score id (unit "u1") none 1
      Runtime.score id (unit "u1") none 1) .alreadyScored
    refused "scores incomplete" (do
      script [0]
      let _ ← Runtime.enroll id (unit "u1") plain
      let _ ← Runtime.admit id (unit "u1")) .scoresIncomplete
    refused "scores incomplete paired" (do
      let pid ← Runtime.register pairedSpec
      let _ ← Runtime.enroll pid (unit "u1") plain
      Runtime.score pid (unit "u1") (some .baseline) 1
      let _ ← Runtime.admit pid (unit "u1")) .scoresIncomplete
    refused "already admitted" (do
      script [0]
      let _ ← admitScored id "u1" 1
      let _ ← Runtime.admit id (unit "u1")) .alreadyAdmitted
    refused "unregistered enrollment rule" (do
      let pid ← Runtime.register { pairedSpec with exclusions := [] }
      let _ ← Runtime.enroll pid (unit "u1") late) (.unregisteredRule "late")
    refused "unregistered baseline rule" (do
      let pid ← Runtime.register { pairedSpec with exclusions := [] }
      let _ ← Runtime.enroll pid (unit "u1") plain
      Runtime.score pid (unit "u1") (some .baseline) (-1)
      Runtime.score pid (unit "u1") (some .candidate) 1
      let _ ← Runtime.admit pid (unit "u1")) (.unregisteredRule "negative")
    let host' : Host Rat := { host with valuation := { host.valuation with digest := digest1 } }
    refused "score digest mismatch at score" (do
      script [0]
      let _ ← Runtime.enroll id (unit "u1") plain
      let st' ← get
      match Store.score host' id (unit "u1") none 1 st' with
      | .ok _ => pure ()
      | .error e => throw e) .scoreDigestMismatch
    refused "score digest mismatch at enroll" (do
      let st' ← get
      match Store.enroll host' id (unit "u1") plain ⟨0, by decide⟩ st' with
      | .ok _ => pure ()
      | .error e => throw e) .scoreDigestMismatch
    refused "score digest mismatch at admit" (do
      script [0]
      let _ ← Runtime.enroll id (unit "u1") plain
      Runtime.score id (unit "u1") none 1
      let st' ← get
      match Store.admit host' id (unit "u1") st' with
      | .ok _ => pure ()
      | .error e => throw e) .scoreDigestMismatch
    checkEq "refusal: duplicate study"
      (match Store.register host id scoredSpec st with
        | .ok _ => none
        | .error e => some e)
      (some .duplicateStudy)
    let evalId : EvaluationId := ⟨"e"⟩
    let twice : Except Error (Evaluation × Store) := do
      let (_, st₁) ← Store.evaluate host id holds evalId st
      let (_, st₂) ← runWith host st₁ (do
        script [0]
        let _ ← admitScored id "u1" 1)
      Store.evaluate host id holds evalId st₂
    checkEq "refusal: duplicate evaluation"
      (match twice with
        | .ok _ => none
        | .error e => some e)
      (some .duplicateEvaluation)

/-- The digest primitive against a fixed SHA-256 vector, the hexadecimal
round trip, and the canonical encoding. -/
def digestTests : Check Unit := do
  let hex := "a6685f3b62d57bfc4935263140bae87fcd48088975c238c1c8455fa2c716659d"
  checkEq "digest: empty prefix" (digest []).toHex hex
  checkEq "digest: hex round trip" (Digest.ofHex? hex) (some (digest []))
  checkEq "digest: invalid hex" (Digest.ofHex? "xyz") none
  checkEq "digest: short hex" (Digest.ofHex? "00") none
  checkEq "digest: runtime digest length" runtimeDigest.toHex.length 64
  checkEq "digest: canonical inputs" (Canonical.inputs []).toList "1:0".toUTF8.toList
  checkEq "digest: canonical rational" (Canonical.rat (1 / 2)).toList "3:1/2".toUTF8.toList
  check "digest: prefixes differ" (digest [.scored 1] != digest [.scored 2])
  check "digest: specifications differ" (specificationDigest scoredSpec != specificationDigest directSpec)
  checkEq "digest: uuid length" (uuidOfTickets ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
    "00000000-0000-4000-8000-000000000000"
  checkEq "digest: uuid of the largest tickets"
    (uuidOfTickets ⟨2 ^ 53 - 1, by decide⟩ ⟨2 ^ 53 - 1, by decide⟩ ⟨2 ^ 53 - 1, by decide⟩)
    "ffffffff-ffff-4fff-bfff-ffffffffffff"

/-- A resumption before any evaluation is stored: the rebuild from scratch,
with no verdicts and no decision, at the empty prefix and after one
admission; nothing is stored by it. -/
def resumeTests : Check Unit := do
  let program : Run (Evaluation × Evaluation) := do
    let id ← Runtime.register scoredSpec
    let r0 ← Runtime.resume id
    let _ ← admitScored id "u1" 5
    let r1 ← Runtime.resume id
    pure (r0, r1)
  match runWith host (Store.initial []) program with
  | .error e => check s!"resume: run failed with {repr e}" false
  | .ok ((r0, r1), st) =>
    checkEq "resume: empty prefix components" r0.components [1, 1]
    checkEq "resume: empty prefix evidence" r0.evidence 1
    checkEq "resume: empty prefix length" r0.prefixLength 0
    checkEq "resume: empty prefix digest" r0.prefixDigest (digest [])
    checkEq "resume: rebuilt components" r1.components [2, 3 / 2]
    checkEq "resume: rebuilt evidence" r1.evidence (7 / 4)
    checkEq "resume: rebuilt prefix length" r1.prefixLength 1
    checkEq "resume: rebuilt verdicts" r1.verdicts []
    checkEq "resume: rebuilt decision" r1.decision .continue
    checkEq "resume: nothing stored" st.evaluationRows.length 0
    checkPredicates "resume" st

/-- Repeating an evaluation's tickets leaves a cache hit intact. A rebuild
refuses the stored identity even in a study with no evaluations. -/
def resumeIdentityTests : Check Unit := do
  let tickets := [1, 2, 3]
  let program : Run (StudyId × StudyId × Evaluation × Evaluation) := do
    let id ← Runtime.register scoredSpec
    let other ← Runtime.register scoredSpec
    script tickets
    let stored ← Runtime.evaluate id holds
    script tickets
    let hit ← Runtime.resume id
    let _ ← admitScored id "u1" 2
    pure (id, other, stored, hit)
  match runWith host (Store.initial []) program with
  | .error e => check s!"resume: repeated tickets failed with {repr e}" false
  | .ok ((id, other, stored, hit), st) =>
    checkEq "resume: repeated tickets on a cache hit" hit stored
    let repeatId (study : StudyId) : Run Evaluation := do
      script tickets
      Runtime.resume study
    checkEq "resume: repeated tickets after an admission"
      (failure (runWith host st (repeatId id))) (some .duplicateEvaluation)
    checkEq "resume: repeated tickets across studies"
      (failure (runWith host st (repeatId other))) (some .duplicateEvaluation)

/-- One hand-built store per run-checkable predicate on which the predicate
is `false`, a fixture for each query, and one on which `evaluationsDecided`
excludes the rows stored after a terminal row, which repeat its decision. -/
def negativeTests : Check Unit := do
  let id : StudyId := ⟨"study"⟩
  let study : Study := Study.registered id scoredSpec
  let base : Store := { Store.initial [] with studies := [study] }
  let enrolled (ordinal : Nat) (ticket : Nat) (selected : Bool) (arm : Option Arm)
      (p : Option Rat) : Enrollment :=
    ⟨ordinal, unit "u1", ⟨ticket % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, selected, arm, p⟩
  let evaluated (n : Nat) (decision : Decision) (components : List Rat) : Evaluation :=
    ⟨⟨s!"e{n}"⟩, n, digest (List.replicate n (Input.scored 0)), components,
      evidenceOf components, holds, decision, runtimeDigest⟩
  check "negative: enrollmentsDense"
    (!enrollmentsDense { base with enrollmentRows := [(id, enrolled 1 0 true none none)] } id)
  check "negative: admissionsScored"
    (!admissionsScored { base with admissionRows := [(id, ⟨0, unit "u1"⟩)] } study)
  check "negative: valuationFixed"
    (!valuationFixed { base with studies := [{ study with scoreDigest := digest1 }] } study)
  check "negative: admissionsDense"
    (!admissionsDense { base with admissionRows := [(id, ⟨1, unit "u1"⟩)] } id)
  check "negative: armsFromTickets"
    (!armsFromTickets
      { base with
        enrollmentRows := [(id, enrolled 0 (2 ^ 52) true (some .candidate) (some (1 / 2)))] }
      id)
  check "negative: propensitiesWithinFloor"
    (!propensitiesWithinFloor
      { base with enrollmentRows := [(id, enrolled 0 0 true (some .candidate) (some 1))] } study)
  let fixedSpec := { assignedSpec with allocation := some (.fixed (1 / 2)) }
  let fixedStudy := Study.registered id fixedSpec
  check "negative: fixed allocation one half recorded as one quarter"
    (!propensitiesWithinFloor
      { base with enrollmentRows := [(id, enrolled 0 0 true (some .candidate) (some (1 / 4)))] }
      fixedStudy)
  let thirdSpec := { assignedSpec with allocation := some (.fixed (1 / 3)) }
  check "fixed allocation one third records the rounded ticket-grid propensity"
    (propensitiesWithinFloor
      { base with
        enrollmentRows := [(id, enrolled 0 0 true (some .candidate) (some (propensity thirdSpec 1)))] }
      (Study.registered id thirdSpec))
  check "negative: propensitiesOnGrid, propensity off the ticket grid"
    (!propensitiesOnGrid
      { base with
        enrollmentRows :=
          [(id, enrolled 0 0 true (some (armOf (1 / 3) ⟨0, by decide⟩)) (some (1 / 3)))] }
      id)
  check "negative: propensitiesOnGrid, count at the top of the grid"
    (!propensitiesOnGrid
      { base with enrollmentRows := [(id, enrolled 0 0 true (some .candidate) (some 1))] } id)
  check "propensitiesOnGrid: a recorded propensity passes"
    (propensitiesOnGrid
      { base with
        enrollmentRows :=
          [(id, enrolled 0 0 true (some .candidate) (some (propensity assignedSpec 2)))] }
      id)
  check "negative: selectionRecorded"
    (!selectionRecorded { base with enrollmentRows := [(id, enrolled 0 0 false none none)] } study)
  let assigned : Study := Study.registered id assignedSpec
  check "negative: inputsComplete, admitted assigned unit without an arm"
    (!inputsComplete
      { base with
        studies := [assigned],
        enrollmentRows := [(id, enrolled 0 0 true none none)],
        scoreRows := [(id, ⟨unit "u1", none, 1, false⟩)],
        admissionRows := [(id, ⟨0, unit "u1"⟩)] }
      assigned)
  check "admissionsScored: admitted assigned unit without an arm passes"
    (admissionsScored
      { base with
        studies := [assigned],
        enrollmentRows := [(id, enrolled 0 0 true none none)],
        scoreRows := [(id, ⟨unit "u1", none, 1, false⟩)],
        admissionRows := [(id, ⟨0, unit "u1"⟩)] }
      assigned)
  check "negative: admittedNotExcluded"
    (!admittedNotExcluded
      { base with
        admissionRows := [(id, ⟨0, unit "u1"⟩)],
        exclusionRows := [(id, ⟨unit "u1", "late"⟩)] }
      id)
  check "negative: evaluationsAbsorbing"
    (!evaluationsAbsorbing
      { base with
        evaluationRows := [(id, evaluated 1 .rejectNull [1, 1]), (id, evaluated 2 .continue [1, 1])] }
      id)
  check "negative: evaluationsSound, prefix longer than the admissions"
    (!evaluationsSound { base with evaluationRows := [(id, evaluated 1 .continue [1, 1])] } study)
  check "negative: evaluationsSound, components not the fold"
    (!evaluationsSound { base with evaluationRows := [(id, evaluated 0 .continue [2, 2])] } study)
  check "negative: specificationDigestsRecorded, digest not the specification's"
    (!specificationDigestsRecorded
      { base with
        studies := [{ study with specificationDigest := digest1 }],
        evaluationRows := [(id, evaluated 0 .continue [1, 1])] }
      id)
  check "negative: specificationDigestsRecorded, study not registered"
    (!specificationDigestsRecorded
      { Store.initial [] with evaluationRows := [(id, evaluated 0 .continue [1, 1])] } id)
  check "negative: specificationDigestsRecorded, digest not the specification's, no evaluation"
    (!specificationDigestsRecorded
      { base with studies := [{ study with specificationDigest := digest1 }] } id)
  check "negative: evaluationsDecided, active study"
    (!evaluationsDecided { base with evaluationRows := [(id, evaluated 0 .rejectNull [1, 1])] } study)
  let terminal : Study := { study with status := .terminal, terminalEvaluation := some ⟨"e2"⟩ }
  check "negative: evaluationsDecided, terminal row"
    (!evaluationsDecided
      { base with studies := [terminal], evaluationRows := [(id, evaluated 2 .exhausted [2, 2])] }
      terminal)
  check "negative: missing terminal evaluation"
    (!evaluationsDecided base terminal)
  check "negative: terminal evaluation belongs to another study"
    (!evaluationsDecided { base with evaluationRows := [(⟨"other"⟩, evaluated 2 .rejectNull [2, 2])] }
      terminal)
  check "negative: terminal evaluation continues"
    (!evaluationsDecided { base with evaluationRows := [(id, evaluated 2 .continue [1, 1])] }
      terminal)
  let terminalThree := { terminal with terminalEvaluation := some ⟨"e3"⟩ }
  let last := evaluated 3 .exhausted [1, 1]
  let suppressed := evaluated 2 .continue [2, 2]
  check "negative: rejection suppressed before terminal evaluation"
    (!evaluationsDecided { base with evaluationRows := [(id, suppressed), (id, last)] } terminalThree)
  check "negative: veto suppressed before terminal evaluation"
    (!evaluationsDecided { base with
      evaluationRows := [(id, { suppressed with verdicts := fails }), (id, last)] } terminalThree)
  check "negative: missing guardrail verdict after terminal evaluation"
    (!evaluationsDecided { base with evaluationRows :=
      [(id, evaluated 2 .rejectNull [2, 2]), (id, { last with verdicts := [], decision := .rejectNull })] }
      terminal)
  check "evaluationsDecided: rows repeating the terminal decision are excluded"
    (evaluationsDecided
      { base with
        studies := [terminal],
        evaluationRows := [(id, evaluated 2 .rejectNull [2, 2]), (id, evaluated 3 .rejectNull [1, 1])] }
      terminal)
  check "negative: scoresBounded, score above the bound"
    (!scoresBounded { base with scoreRows := [(id, ⟨unit "u1", none, 5, false⟩)] } study)
  let direct : Study := Study.registered id directSpec
  check "negative: scoresBounded, negative e-factor"
    (!scoresBounded
      { base with studies := [direct], scoreRows := [(id, ⟨unit "u1", none, -1, false⟩)] } direct)
  check "negative: budgetsDistinct" (!budgetsDistinct (Store.initial [⟨⟨"a"⟩, 1⟩, ⟨⟨"a"⟩, 1⟩]))
  check "negative: budgetsNonneg" (!budgetsNonneg (Store.initial [⟨⟨"a"⟩, -1⟩]))

/-- The cache theorems on stored rows: the cached fold, the continued fold
and the rebuilt fold agree. -/
def cacheTests : Check Unit := do
  let rules := scoredSpec.stakes.rules
  let pre : List Input := [.scored 2, .scored 1]
  let rest : List Input := [.scored (-1)]
  let c : Cache := ⟨2, digest pre, scoredSpec.evaluate rules pre⟩
  checkEq "cache: matching entry" (evaluateWith c scoredSpec rules (pre ++ rest))
    (scoredSpec.evaluate rules (pre ++ rest))
  checkEq "cache: stale digest rebuilds"
    (evaluateWith { c with prefixDigest := digest0 } scoredSpec rules (pre ++ rest))
    (scoredSpec.evaluate rules (pre ++ rest))
  checkEq "cache: too long rebuilds"
    (evaluateWith { c with prefixLength := 5 } scoredSpec rules (pre ++ rest))
    (scoredSpec.evaluate rules (pre ++ rest))
  checkEq "cache: matching entry is continued, not rebuilt"
    (evaluateWith { c with components := [7, 11] } scoredSpec rules (pre ++ rest)) [7 / 2, 33 / 4]
  let e : Evaluation := ⟨⟨"e"⟩, 2, digest pre, scoredSpec.evaluate rules pre, 39 / 16, [],
    .continue, runtimeDigest⟩
  checkEq "cache: continueFrom" (continueFrom scoredSpec rules e pre rest)
    (scoredSpec.evaluate rules (pre ++ rest))
  checkEq "cache: continueFrom rebuilds on mismatch"
    (continueFrom scoredSpec rules { e with prefixLength := 1 } pre rest)
    (scoredSpec.evaluate rules (pre ++ rest))
  checkEq "cache: continueFrom continues, not rebuilds"
    (continueFrom scoredSpec rules { e with components := [7, 11] } pre rest) [7 / 2, 33 / 4]
  checkEq "cache: evidenceOf" (evidenceOf (scoredSpec.evaluate rules pre)) (39 / 16)
  checkEq "cache: acceptedPrefix orders by position"
    ((acceptedPrefix [⟨2, unit "c"⟩, ⟨0, unit "a"⟩, ⟨1, unit "b"⟩]).map (·.unit.value))
    ["a", "b", "c"]

private def winnerSpec : StudySpec :=
  { scoredSpec with
    bound := 1, alpha := 1 / 20, minAdmitted := 1, maxAdmitted := 10,
    stakes := .constantGrid [0], exclusions := [], conditions := [] }

private def winnersFirst (sign : Fin 10 → Bool) : Run Evaluation := do
  let id ← Runtime.register winnerSpec
  for i in List.finRange 10 do
    let _ ← Runtime.enroll id (unit (toString i.val)) plain
  for i in List.finRange 10 do
    Runtime.score id (unit (toString i.val)) none (if sign i then 1 else -1)
  for i in ((List.finRange 10).filter sign).take 5 do
    let _ ← Runtime.admit id (unit (toString i.val))
  Runtime.evaluate id []

private def signs (mask : Nat) : Fin 10 → Bool := fun i => mask.testBit i.val

private def fiveWinners (mask : Nat) : Bool := (List.finRange 10).countP (signs mask) ≥ 5

example : (List.range (2 ^ 10)).countP fiveWinners = 638 := by decide +kernel

example : (638 : Rat) / 1024 > winnerSpec.alpha := by decide +kernel

/-- Unrestricted admission after scoring rejects on 638 of the 1024 fair sign vectors. -/
def winnerTests : Check Unit := do
  let alternating : Fin 10 → Bool := fun i => i.val % 2 == 1
  let xs := (List.finRange 10).map fun i => Input.scored (if alternating i then 1 else -1)
  checkEq "enrollment order" (winnerSpec.evidence winnerSpec.stakes.components xs) 0
  match runWith host (Store.initial []) (winnersFirst alternating) with
  | .error e => check s!"winners first: {repr e}" false
  | .ok (e, st) =>
    checkEq "winners first: evidence" e.evidence 32
    checkEq "winners first: decision" e.decision .rejectNull
    checkPredicates "winners first" st
  let mut rejections := 0
  for mask in List.range (2 ^ 10) do
    match runWith host (Store.initial []) (winnersFirst (signs mask)) with
    | .error e => check s!"winners first {mask}: {repr e}" false
    | .ok (e, _) =>
      checkEq s!"winners first {mask}" (e.decision == .rejectNull) (fiveWinners mask)
      if e.decision == .rejectNull then rejections := rejections + 1
  checkEq "winners first: rejections" rejections 638

def tests : Check Unit := do
  scoredTests
  winnerTests
  vetoTests
  exhaustedTests
  directTests
  pairedTests
  assignedTests
  allocationTests
  predictableTests
  budgetTests
  refusalTests
  digestTests
  cacheTests
  resumeTests
  resumeIdentityTests
  negativeTests

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "runtime tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
