import Savi.Runtime.InMemory

/-!
Fixtures of the store's tests: the host, one specification per design, the
verdicts, and one program per design written once against the `Runtime`
class, so that the in-memory runtime and the PostgreSQL runtime run the same
script and their results are compared. A program that draws specific tickets
takes the scripting of the next tickets as an argument, since the ticket
source is the host's.
-/

namespace Savi.Scripts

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
      excludeAtEnrollment := fun d =>
        if d.attributes.contains ("late", "yes") then some "late" else none
      excludeByBaseline := fun b => if b < 0 then some "negative" else none }
  stakeRule := some ⟨digest1, [halving]⟩

/-- The host with another valuation digest. -/
def otherHost : Host Rat := { host with valuation := { host.valuation with digest := digest1 } }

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

/-- The direct design. -/
def directSpec : StudySpec := { scoredSpec with design := .direct, bound := 0 }

/-- The paired design. -/
def pairedSpec : StudySpec := { scoredSpec with design := .paired }

/-- The assigned design with an adaptive floor of `1 / 10` and one stake
component. -/
def assignedSpec : StudySpec :=
  { scoredSpec with design := .assigned, allocation := some (.adaptive (1 / 10)),
                    stakes := .constantGrid [0] }

/-- The scored design under the predictable stake rule `halving`. -/
def predictableSpec : StudySpec := { scoredSpec with stakes := .predictable "halving" digest1 }

/-- The scored design selecting half the tickets. -/
def ratioSpec : StudySpec := { scoredSpec with selection := .ratio (1 / 2) }

/-- The scored design with a fixed allocation, which records no arm. -/
def scoredAllocationSpec : StudySpec := { scoredSpec with allocation := some (.fixed (1 / 2)) }

/-- The paired design with a fixed allocation of `1 / 2`. -/
def pairedAllocationSpec : StudySpec := { pairedSpec with allocation := some (.fixed (1 / 2)) }

/-- The error budget account of the budget program. -/
def account : AccountId := ⟨"account"⟩

/-- The scored design charging `alpha = 1 / 20` to the account. -/
def budgetSpec : StudySpec := { scoredSpec with alpha := 1 / 20, budgetAccount := some account }

/-- The scored design with three conditions whose names `C1`, `a-2` and
`a2` are ordered `C1, a-2, a2` by code point and `a-2, a2, C1` or
`a2, a-2, C1` by a natural-language collation, registered in neither
order. -/
def conditionsSpec : StudySpec :=
  { scoredSpec with conditions := [⟨"a2", "the second condition"⟩, ⟨"C1", "the first condition"⟩,
                                   ⟨"a-2", "the third condition"⟩] }

/-- The budget of the account: `1 / 10`, room for two studies. -/
def budgets : List ErrorBudget := [⟨account, 1 / 10⟩]

/-- Every specification of the fixtures. -/
def specs : List StudySpec :=
  [scoredSpec, directSpec, pairedSpec, assignedSpec, predictableSpec, ratioSpec,
   scoredAllocationSpec, pairedAllocationSpec, budgetSpec, conditionsSpec]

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

/-- Verdicts on the three conditions of `conditionsSpec` submitted out of
name order: `a2` fails, `C1` holds, `a-2` fails. -/
def mixedVerdicts : List Verdict :=
  [⟨"a2", false, digest0⟩, ⟨"C1", true, digest0⟩, ⟨"a-2", false, digest0⟩]

/-- `mixedVerdicts` in code-point order of their names. -/
def sortedVerdicts : List Verdict :=
  [⟨"C1", true, digest0⟩, ⟨"a-2", false, digest0⟩, ⟨"a2", false, digest0⟩]

/-- Enrolls, scores and admits a unit without an arm, returning the
admission result. -/
def admitScored {m : Type → Type} [Monad m] [Runtime m] (id : StudyId) (u : String) (value : Rat) :
    m (Option String) := do
  let _ ← Runtime.enroll id (unit u) plain
  Runtime.score id (unit u) none value
  Runtime.admit id (unit u)

/-- What the scored program returns. -/
structure ScoredOutcome where
  /-- The study. -/
  id : StudyId
  /-- The three admission results. -/
  admitted : List (Option String)
  /-- The evaluation after the first unit. -/
  e1 : Evaluation
  /-- The resumption after the first evaluation. -/
  resumed1 : Evaluation
  /-- The resumption after the second admission, before its evaluation. -/
  resumed2 : Evaluation
  /-- The evaluation after the second unit, which rejects the null. -/
  e2 : Evaluation
  /-- The evaluation after the third unit, which repeats the decision. -/
  e3 : Evaluation
  /-- The resumption after the third evaluation. -/
  resumed3 : Evaluation
  /-- The study read at the end. -/
  view : StudyView
deriving BEq, Repr

/-- A scored study: two units with clipped scores `2` and `1` reach the
threshold at the registered minimum; a third unit, evaluated with a failing
verdict, repeats the terminal decision. -/
def scored (m : Type → Type) [Monad m] [Runtime m] : m ScoredOutcome := do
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
  pure ⟨id, [r1, r2, r3], e1, resumed1, resumed2, e2, e3, resumed3, view⟩

/-- A vetoed decision: the evidence reaches the threshold but the condition
fails. -/
def veto (m : Type → Type) [Monad m] [Runtime m] : m (StudyId × Evaluation) := do
  let id ← Runtime.register scoredSpec
  let _ ← admitScored id "u1" 2
  let _ ← admitScored id "u2" 2
  let e ← Runtime.evaluate id fails
  pure (id, e)

/-- An exhausted study: three units below the threshold. -/
def exhausted (m : Type → Type) [Monad m] [Runtime m] : m (StudyId × Evaluation × Evaluation) := do
  let id ← Runtime.register scoredSpec
  let _ ← admitScored id "u1" 0
  let _ ← admitScored id "u2" 0
  let e2 ← Runtime.evaluate id holds
  let _ ← admitScored id "u3" 0
  let e3 ← Runtime.evaluate id holds
  pure (id, e2, e3)

/-- A direct study: e-factors `3` and `1 / 2`. -/
def direct (m : Type → Type) [Monad m] [Runtime m] : m (StudyId × Evaluation × StudyView) := do
  let id ← Runtime.register directSpec
  let _ ← admitScored id "u1" 3
  let _ ← admitScored id "u2" (1 / 2)
  let e ← Runtime.evaluate id holds
  let view ← Runtime.read id
  pure (id, e, view)

/-- What the paired program returns. -/
structure PairedOutcome where
  /-- The study. -/
  id : StudyId
  /-- The admission results of the first three units. -/
  admitted : List (Option String)
  /-- The evaluation after the fourth unit. -/
  e : Evaluation
  /-- The study read at the end. -/
  view : StudyView
  /-- The result of admitting the excluded second unit again. -/
  again : Option String
deriving BEq, Repr

/-- A paired study: scores of both arms per unit, the candidate score `3`
clipped to `2`, the baseline rule excluding a negative baseline, and the
enrollment rule excluding a unit whose data says `late`. -/
def paired (m : Type → Type) [Monad m] [Runtime m] : m PairedOutcome := do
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
  let again ← Runtime.admit id (unit "u2")
  pure ⟨id, [r1, r2, r3], e, view, again⟩

/-- What the assigned program returns. -/
structure AssignedOutcome where
  /-- The study. -/
  id : StudyId
  /-- The first enrollment, at propensity `1 / 2` with a ticket of `0`. -/
  en1 : Enrollment
  /-- The second enrollment, at the propensity of the evidence `2` with the
  largest ticket. -/
  en2 : Enrollment
  /-- The evaluation after the first unit. -/
  e1 : Evaluation
  /-- The evaluation after the second unit. -/
  e2 : Evaluation
  /-- The study read at the end. -/
  view : StudyView
deriving BEq, Repr

/-- An assigned study with an adaptive allocation: the first unit enrolls
at propensity `1 / 2` and a ticket of `0` draws the candidate arm; the
second enrolls at the propensity of the evidence `2` and a ticket of
`2^53 - 1` draws the baseline arm. -/
def assigned (m : Type → Type) [Monad m] [Runtime m] (script : List Nat → m Unit) :
    m AssignedOutcome := do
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
  pure ⟨id, en1, en2, e1, e2, view⟩

/-- Only a comparative design records an arm: a scored study with an
allocation enrolls without an arm or a propensity, and a paired study with a
fixed allocation of `1 / 2` records both, a ticket of `0` drawing the
candidate arm. -/
def allocation (m : Type → Type) [Monad m] [Runtime m] (script : List Nat → m Unit) :
    m (StudyId × StudyId × Enrollment × Enrollment) := do
  let a ← Runtime.register scoredAllocationSpec
  let en1 ← Runtime.enroll a (unit "u1") plain
  let b ← Runtime.register pairedAllocationSpec
  script [0]
  let en2 ← Runtime.enroll b (unit "u1") plain
  pure (a, b, en1, en2)

/-- A predictable stake rule bound at registration: under `halving` the
stakes are `1 / 2` then `1 / 4`, so scores `2, 2` give the wealth
`15 / 8`. -/
def predictable (m : Type → Type) [Monad m] [Runtime m] : m (StudyId × Evaluation) := do
  let id ← Runtime.register predictableSpec
  let _ ← admitScored id "u1" 2
  let _ ← admitScored id "u2" 2
  let e ← Runtime.evaluate id holds
  pure (id, e)

/-- What the conditions program returns. -/
structure ConditionsOutcome where
  /-- The study. -/
  id : StudyId
  /-- The vetoed evaluation. -/
  e : Evaluation
  /-- The resumption after it. -/
  resumed : Evaluation
  /-- The study read at the end. -/
  view : StudyView
deriving BEq, Repr

/-- A study with three conditions evaluated with the given verdicts to a
vetoed decision: two units at the threshold, then the verdicts, the
resumption and the read view. -/
def conditions (m : Type → Type) [Monad m] [Runtime m] (verdicts : List Verdict) :
    m ConditionsOutcome := do
  let id ← Runtime.register conditionsSpec
  let _ ← admitScored id "u1" 2
  let _ ← admitScored id "u2" 2
  let e ← Runtime.evaluate id verdicts
  let resumed ← Runtime.resume id
  let view ← Runtime.read id
  pure ⟨id, e, resumed, view⟩

/-- The error budget: an account of bound `1 / 10` takes two studies of
`alpha = 1 / 20`. -/
def budget (m : Type → Type) [Monad m] [Runtime m] : m (StudyId × StudyId) := do
  let a ← Runtime.register budgetSpec
  let b ← Runtime.register budgetSpec
  pure (a, b)

/-- A program expected to be refused, with the refusal. -/
structure Refusal where
  /-- The name of the case. -/
  name : String
  /-- The program, taking the scripting of the next tickets. -/
  program : ∀ (m : Type → Type) [Monad m] [Runtime m], (List Nat → m Unit) → m Unit
  /-- The expected refusal. -/
  expected : Savi.Error

/-- The refusals on a fresh store. -/
def freshRefusals : List Refusal :=
  [⟨"invalid specification",
    fun _ _ _ _ => do let _ ← Runtime.register { scoredSpec with alpha := 1 },
    .invalidSpecification "alpha must lie strictly between 0 and 1"⟩,
   ⟨"score digest mismatch at registration",
    fun _ _ _ _ => do let _ ← Runtime.register { scoredSpec with scoreDigest := digest1 },
    .scoreDigestMismatch⟩,
   ⟨"invalid specification before missing account",
    fun _ _ _ _ => do let _ ← Runtime.register { budgetSpec with alpha := 1 },
    .invalidSpecification "alpha must lie strictly between 0 and 1"⟩,
   ⟨"score digest mismatch before missing account",
    fun _ _ _ _ => do let _ ← Runtime.register { budgetSpec with scoreDigest := digest1 },
    .scoreDigestMismatch⟩,
   ⟨"unknown study at enrollment",
    fun _ _ _ _ => do let _ ← Runtime.enroll ⟨"00000000-0000-4000-8000-000000000000"⟩ (unit "u1") plain,
    .unknownStudy⟩,
   ⟨"unknown study at read",
    fun _ _ _ _ => do let _ ← Runtime.read ⟨"00000000-0000-4000-8000-000000000000"⟩,
    .unknownStudy⟩,
   ⟨"unknown study at resumption",
    fun _ _ _ _ => do let _ ← Runtime.resume ⟨"00000000-0000-4000-8000-000000000000"⟩,
    .unknownStudy⟩,
   ⟨"unbound predictable digest",
    fun _ _ _ _ => do
      let _ ← Runtime.register { predictableSpec with stakes := .predictable "other" digest0 },
    .stakeRuleMismatch⟩,
   ⟨"unknown account",
    fun _ _ _ _ => do let _ ← Runtime.register { budgetSpec with budgetAccount := some ⟨"other"⟩ },
    .unknownAccount⟩]

/-- A stage of refusals: a setup run on both runtimes, which yields the
study the refusals address, then the refusals, each one operation that
writes nothing. The setup takes the study of the previous stage. -/
structure Stage where
  /-- The name of the stage. -/
  name : String
  /-- The setup, taking the previous stage's study and the scripting of the
  next tickets, returning the study the refusals address. -/
  setup : ∀ (m : Type → Type) [Monad m] [Runtime m], StudyId → (List Nat → m Unit) → m StudyId
  /-- The refusals on the study the setup returned. -/
  refusals : StudyId → List Refusal

/-- The stages after the scored program, on its terminal study: the
evaluation at the terminal prefix is refused, and after a fourth unit is
admitted the verdicts are held to the registered conditions. -/
def scoredStages : List Stage :=
  [⟨"terminal prefix", fun _ _ _ id _ => pure id, fun id =>
    [⟨"evaluate again at the terminal prefix",
      fun _ _ _ _ => do let _ ← Runtime.evaluate id holds, .alreadyEvaluated⟩]⟩,
   ⟨"fourth unit", fun _ _ _ id _ => do let _ ← admitScored id "u4" 1; pure id, fun id =>
    [⟨"verdicts mismatch", fun _ _ _ _ => do let _ ← Runtime.evaluate id [], .verdictsMismatch⟩,
     ⟨"duplicate verdict", fun _ _ _ _ => do let _ ← Runtime.evaluate id (holds ++ holds),
      .verdictsMismatch⟩]⟩]

/-- The stages on a registered ratio study, whose enrollments are scripted
so that a ticket of `2^52` is not selected and a ticket of `0` is: the
refusals of scoring and admission on units not enrolled, not selected,
scored twice or admitted twice, and, on studies registered along the way,
of the arm under `paired`, of exclusion rules not registered, and of a
negative e-factor. -/
def ratioStages : List Stage :=
  [⟨"fresh", fun _ _ _ id _ => pure id, fun id =>
    [⟨"not enrolled at scoring", fun _ _ _ _ => Runtime.score id (unit "nobody") none 1,
      .notEnrolled⟩,
     ⟨"not enrolled at admission", fun _ _ _ _ => do let _ ← Runtime.admit id (unit "nobody"),
      .notEnrolled⟩]⟩,
   ⟨"unselected unit", fun _ _ _ id script => do
      script [2 ^ 52]
      let _ ← Runtime.enroll id (unit "n1") plain
      pure id, fun id =>
    [⟨"duplicate unit", fun _ _ _ _ => do let _ ← Runtime.enroll id (unit "n1") plain,
      .duplicateUnit⟩,
     ⟨"not selected at scoring", fun _ _ _ _ => Runtime.score id (unit "n1") none 1, .notSelected⟩,
     ⟨"not selected at admission", fun _ _ _ _ => do let _ ← Runtime.admit id (unit "n1"),
      .notSelected⟩]⟩,
   ⟨"selected unit", fun _ _ _ id script => do
      script [0]
      let _ ← Runtime.enroll id (unit "s1") plain
      pure id, fun id =>
    [⟨"arm not allowed", fun _ _ _ _ => Runtime.score id (unit "s1") (some .baseline) 1,
      .armNotAllowed⟩,
     ⟨"scores incomplete", fun _ _ _ _ => do let _ ← Runtime.admit id (unit "s1"),
      .scoresIncomplete⟩]⟩,
   ⟨"scored unit", fun _ _ _ id _ => do Runtime.score id (unit "s1") none 1; pure id, fun id =>
    [⟨"already scored", fun _ _ _ _ => Runtime.score id (unit "s1") none 1, .alreadyScored⟩]⟩,
   ⟨"admitted unit", fun _ _ _ id _ => do let _ ← Runtime.admit id (unit "s1"); pure id, fun id =>
    [⟨"already admitted", fun _ _ _ _ => do let _ ← Runtime.admit id (unit "s1"),
      .alreadyAdmitted⟩]⟩,
   ⟨"paired unit", fun _ _ _ _ _ => do
      let pid ← Runtime.register pairedSpec
      let _ ← Runtime.enroll pid (unit "u1") plain
      pure pid, fun pid =>
    [⟨"arm required", fun _ _ _ _ => Runtime.score pid (unit "u1") none 1, .armRequired⟩]⟩,
   ⟨"paired baseline", fun _ _ _ pid _ => do
      Runtime.score pid (unit "u1") (some .baseline) 1
      pure pid, fun pid =>
    [⟨"scores incomplete under paired", fun _ _ _ _ => do let _ ← Runtime.admit pid (unit "u1"),
      .scoresIncomplete⟩]⟩,
   ⟨"no rules", fun _ _ _ _ _ => Runtime.register { pairedSpec with exclusions := [] }, fun qid =>
    [⟨"unregistered enrollment rule", fun _ _ _ _ => do let _ ← Runtime.enroll qid (unit "u1") late,
      .unregisteredRule "late"⟩]⟩,
   ⟨"no rules baseline", fun _ _ _ qid _ => do
      let _ ← Runtime.enroll qid (unit "u1") plain
      Runtime.score qid (unit "u1") (some .baseline) (-1)
      Runtime.score qid (unit "u1") (some .candidate) 1
      pure qid, fun qid =>
    [⟨"unregistered baseline rule", fun _ _ _ _ => do let _ ← Runtime.admit qid (unit "u1"),
      .unregisteredRule "negative"⟩]⟩,
   ⟨"direct unit", fun _ _ _ _ _ => do
      let did ← Runtime.register directSpec
      let _ ← Runtime.enroll did (unit "u1") plain
      pure did, fun did =>
    [⟨"negative e-factor", fun _ _ _ _ => Runtime.score did (unit "u1") none (-1),
      .negativeEFactor⟩]⟩]

/-- The refusals under the other host, whose valuation digest is not the
study's: on the ratio study after its stages, whose unit `s1` is enrolled,
scored and admitted under the host. -/
def hostRefusals (id : StudyId) : List Refusal :=
  [⟨"score digest mismatch at scoring", fun _ _ _ _ => Runtime.score id (unit "s1") none 1,
    .scoreDigestMismatch⟩,
   ⟨"score digest mismatch at enrollment",
    fun _ _ _ _ => do let _ ← Runtime.enroll id (unit "h1") plain, .scoreDigestMismatch⟩,
   ⟨"score digest mismatch at admission",
    fun _ _ _ _ => do let _ ← Runtime.admit id (unit "s1"), .scoreDigestMismatch⟩]

/-- The refusal of a third charge after the budget program. -/
def budgetRefusals : List Refusal :=
  [⟨"third charge exceeds the budget", fun _ _ _ _ => do let _ ← Runtime.register budgetSpec,
    .budgetExceeded⟩]

end Savi.Scripts
