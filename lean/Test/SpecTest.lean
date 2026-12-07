import Savi.Spec.Study
import Savi.Spec.Evaluate
import Savi.Spec.Host
import Savi.Spec.Assign

/-!
Unit tests of the specification layer on exact rationals: the validity
check on representative specifications, selection and assignment at the
ticket boundaries, the propensity within the floor and as a count of
tickets over `2^53`, the constant grid of stakes and its rules, the
evaluation functions read through a specification, once per design, and
the evaluation under a host's stake rule.
Every failure is printed and the process exits nonzero.
-/

open Savi

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

/-- The all-zero digest. -/
def digest0 : Digest := ⟨ByteArray.mk (Array.replicate 32 0), rfl⟩

/-- The ticket with value `v`. -/
def ticket (v : Nat) (h : v < 2 ^ 53 := by decide) : Ticket := ⟨v, h⟩

/-- A stake rule that halves the stake at every step: `1 / 2^(n + 1)` at
step `n`, the accepted prefix before the step having length `n`. -/
def halving (q : List Input) : Stake :=
  let value : Rat := 1 / 2 ^ (q.length + 1)
  have bounds := StakePolicy.mem_components (policy := .constantGrid [q.length + 1])
    (stake := value) List.mem_cons_self
  ⟨value, Rat.le_of_lt bounds.1, bounds.2⟩

/-- A stake rule reading the last admitted unit: `1 / 4` after a scored unit
with a negative score, and `1 / 2` otherwise, including on the empty
prefix. -/
def afterLoss (q : List Input) : Stake :=
  let half : Stake := ⟨1 / 2, by grind, by grind⟩
  match q.getLast? with
  | some (.scored d) => if d < 0 then ⟨1 / 4, by grind, by grind⟩ else half
  | _ => half

/-- A host's stake rule with two components. -/
def hostRule : StakeRule := ⟨digest0, [halving, afterLoss]⟩

/-- The failure of a check, if it fails. -/
def failure : Except String Unit → Option String
  | .ok () => none
  | .error reason => some reason

/-- A valid specification of the scored design. -/
def scoredSpec : StudySpec where
  design := .scored
  bound := 2
  margin := 0
  alpha := 1 / 20
  minAdmitted := 10
  maxAdmitted := 100
  stakes := .constantGrid [1, 2, 3]
  selection := .all
  allocation := none
  exclusions := [⟨"late", .enrollment⟩]
  conditions := [⟨"c1", "the first condition"⟩, ⟨"c2", "the second condition"⟩]
  scoreDigest := digest0
  budgetAccount := some ⟨"account"⟩

/-- A valid specification of the assigned design with an adaptive
allocation. -/
def assignedSpec : StudySpec :=
  { scoredSpec with design := .assigned, allocation := some (.adaptive (1 / 10)) }

/-- A valid specification of the direct design, whose bound is unused. -/
def directSpec : StudySpec := { scoredSpec with design := .direct, bound := 0 }

/-- A valid specification of the paired design with a selection ratio and a
fixed allocation. -/
def pairedSpec : StudySpec :=
  { scoredSpec with design := .paired, selection := .ratio (1 / 2),
                    allocation := some (.fixed (1 / 3)) }

def validationTests : Check Unit := do
  checkEq "scored valid" (failure scoredSpec.validate) none
  checkEq "assigned valid" (failure assignedSpec.validate) none
  checkEq "direct valid" (failure directSpec.validate) none
  checkEq "paired valid" (failure pairedSpec.validate) none
  checkEq "predictable policy valid"
    (failure { scoredSpec with stakes := .predictable "host" digest0 }.validate) none
  checkEq "alpha one" (failure { scoredSpec with alpha := 1 }.validate)
    (some "alpha must lie strictly between 0 and 1")
  checkEq "alpha zero" (failure { scoredSpec with alpha := 0 }.validate)
    (some "alpha must lie strictly between 0 and 1")
  checkEq "bound zero" (failure { scoredSpec with bound := 0 }.validate)
    (some "a score design needs 0 < bound and 0 ≤ margin < bound")
  checkEq "margin at bound" (failure { scoredSpec with margin := 2 }.validate)
    (some "a score design needs 0 < bound and 0 ≤ margin < bound")
  checkEq "margin negative" (failure { scoredSpec with margin := -1 }.validate)
    (some "a score design needs 0 < bound and 0 ≤ margin < bound")
  checkEq "window empty prefix" (failure { scoredSpec with minAdmitted := 0 }.validate)
    (some "the window needs 0 < minAdmitted ≤ maxAdmitted")
  checkEq "window reversed" (failure { scoredSpec with minAdmitted := 200 }.validate)
    (some "the window needs 0 < minAdmitted ≤ maxAdmitted")
  checkEq "assigned without allocation"
    (failure { assignedSpec with allocation := none }.validate)
    (some "the assigned design needs an allocation")
  checkEq "floor at half" (failure { assignedSpec with allocation := some (.adaptive (1 / 2)) }.validate)
    (some "an adaptive floor must lie strictly between 0 and 1/2")
  checkEq "floor zero" (failure { assignedSpec with allocation := some (.adaptive 0) }.validate)
    (some "an adaptive floor must lie strictly between 0 and 1/2")
  checkEq "duplicate condition"
    (failure { scoredSpec with conditions := [⟨"c1", "a"⟩, ⟨"c1", "b"⟩] }.validate)
    (some "condition names and exclusion rule names must be distinct")
  checkEq "duplicate exclusion"
    (failure { scoredSpec with exclusions := [⟨"r", .enrollment⟩, ⟨"r", .baselineOutcome⟩] }.validate)
    (some "condition names and exclusion rule names must be distinct")
  checkEq "fixed one" (failure { pairedSpec with allocation := some (.fixed 1) }.validate)
    (some "a fixed propensity must lie strictly between 0 and 1")
  checkEq "fixed zero" (failure { pairedSpec with allocation := some (.fixed 0) }.validate)
    (some "a fixed propensity must lie strictly between 0 and 1")
  checkEq "ratio zero" (failure { scoredSpec with selection := .ratio 0 }.validate)
    (some "a selection ratio must lie in (0, 1]")
  checkEq "ratio above one" (failure { scoredSpec with selection := .ratio 2 }.validate)
    (some "a selection ratio must lie in (0, 1]")
  checkEq "ratio one" (failure { scoredSpec with selection := .ratio 1 }.validate) none
  checkEq "empty grid" (failure { scoredSpec with stakes := .constantGrid [] }.validate)
    (some "a constant grid needs at least one exponent")
  checkEq "assigned with ratio"
    (failure { assignedSpec with selection := .ratio (1 / 2) }.validate)
    (some "the assigned design selects every enrolled unit")
  checkEq "first failure reported"
    (failure { scoredSpec with alpha := 1, bound := 0 }.validate)
    (some "alpha must lie strictly between 0 and 1")
  checkEq "valid decided" (Decidable.decide scoredSpec.Valid) true
  checkEq "invalid decided" (Decidable.decide { scoredSpec with alpha := 1 }.Valid) false

def selectionTests : Check Unit := do
  let half : StudySpec := { scoredSpec with selection := .ratio (1 / 2) }
  let whole : StudySpec := { scoredSpec with selection := .ratio 1 }
  checkEq "all selects zero" (selected scoredSpec (ticket 0)) true
  checkEq "all selects last" (selected scoredSpec (ticket (Ticket.space - 1))) true
  checkEq "half selects below" (selected half (ticket (2 ^ 52 - 1))) true
  checkEq "half rejects at" (selected half (ticket (2 ^ 52))) false
  checkEq "whole selects last" (selected whole (ticket (Ticket.space - 1))) true
  checkEq "armOf half below" (armOf (1 / 2) (ticket (2 ^ 52 - 1))) .candidate
  checkEq "armOf half at" (armOf (1 / 2) (ticket (2 ^ 52))) .baseline
  checkEq "armOf zero" (armOf 0 (ticket 0)) .baseline
  checkEq "armOf negative" (armOf (-1) (ticket 0)) .baseline
  checkEq "armOf one" (armOf 1 (ticket (Ticket.space - 1))) .candidate
  checkEq "armOf three below" (armOf (3 / 2 ^ 53) (ticket 2)) .candidate
  checkEq "armOf three at" (armOf (3 / 2 ^ 53) (ticket 3)) .baseline
  checkEq "tickets below eight" (Ticket.below 8).length 8
  checkEq "candidates among tickets below eight"
    ((Ticket.below 8).countP fun t => decide (armOf (3 / 2 ^ 53) t = .candidate)) 3
  checkEq "candidates among tickets below two"
    ((Ticket.below 2).countP fun t => decide (armOf (3 / 2 ^ 53) t = .candidate)) 2

/-- Whether `p` is `k / 2^53` for an integer `k`. -/
def countOverSpace (p : Rat) : Bool := (p * 2 ^ 53).den == 1

def propensityTests : Check Unit := do
  let adaptive (e : Rat) : Rat := propensity assignedSpec e
  checkEq "no allocation" (propensity scoredSpec 7) (1 / 2)
  checkEq "fixed third" (propensity pairedSpec 7) (3002399751580331 / 9007199254740992)
  checkEq "fixed half exact"
    (propensity { pairedSpec with allocation := some (.fixed (1 / 2)) } 7) (1 / 2)
  checkEq "fixed near one kept below one"
    (propensity { pairedSpec with allocation := some (.fixed (1 - 1 / 2 ^ 60)) } 7)
    ((2 ^ 53 - 1 : Nat) / 2 ^ 53)
  checkEq "fixed near zero kept above zero"
    (propensity { pairedSpec with allocation := some (.fixed (1 / 2 ^ 60)) } 7) (1 / 2 ^ 53)
  checkEq "adaptive at evidence one" (adaptive 1) (1 / 2)
  let n : Rat := Ticket.space
  checkEq "adaptive rounds a half-ticket tie upward"
    (adaptive ((n + 1) / (n - 1)) * n) (n / 2 + 1)
  checkEq "adaptive at evidence three" (adaptive 3) (3 / 4)
  checkEq "adaptive at evidence zero" (adaptive 0) (900719925474100 / 9007199254740992)
  checkEq "adaptive at large evidence" (adaptive 1000000) (8106479329266892 / 9007199254740992)
  checkEq "adaptive at floor half"
    (propensity { assignedSpec with allocation := some (.adaptive (1 / 2)) } 3) (1 / 2)
  for e in [0, 1 / 3, 1, 3, 9, 1000000] do
    check s!"adaptive within floor at {e}" (1 / 10 ≤ adaptive e && adaptive e ≤ 9 / 10)
    check s!"adaptive is a count over 2^53 at {e}" (countOverSpace (adaptive e))
  check "fixed is a count over 2^53" (countOverSpace (propensity pairedSpec 7))
  check "no allocation is a count over 2^53" (countOverSpace (propensity scoredSpec 7))
  checkEq "candidate below index" (armOf (adaptive 0) (ticket 900719925474099)) .candidate
  checkEq "baseline at index" (armOf (adaptive 0) (ticket 900719925474100)) .baseline

def stakeTests : Check Unit := do
  checkEq "constant grid" (StakePolicy.constantGrid [1, 2, 3]).components [1 / 2, 1 / 4, 1 / 8]
  checkEq "constant grid zero exponent" (StakePolicy.constantGrid [0]).components [1]
  checkEq "empty grid components" (StakePolicy.constantGrid []).components []
  checkEq "predictable" (StakePolicy.predictable "host" digest0).components []
  let grid := StakePolicy.constantGrid [1, 2, 3]
  checkEq "constant grid rules" (grid.rules.map fun rule => rule []) [1 / 2, 1 / 4, 1 / 8]
  checkEq "constant grid rules ignore the prefix"
    (grid.rules.map fun rule => rule [.scored 2, .scored (-2)]) [1 / 2, 1 / 4, 1 / 8]
  checkEq "empty grid rules" (StakePolicy.constantGrid []).rules.length 0
  checkEq "predictable rules" (StakePolicy.predictable "host" digest0).rules.length 0
  checkEq "host rule components" hostRule.components.length 2
  checkEq "host rule digest" hostRule.digest digest0

def evaluationTests : Check Unit := do
  checkEq "efactor scored" (scoredSpec.efactor (1 / 2) (.scored 2)) (3 / 2)
  checkEq "efactor direct" (directSpec.efactor (1 / 2) (.direct 3)) 3
  checkEq "efactor paired" (pairedSpec.efactor (1 / 2) (.paired 2)) (3 / 2)
  checkEq "efactor assigned candidate"
    (assignedSpec.efactor (1 / 2) (.assigned .candidate (1 / 2) 2)) (3 / 2)
  checkEq "efactor assigned baseline"
    (assignedSpec.efactor (1 / 2) (.assigned .baseline (1 / 2) 2)) (1 / 2)
  checkEq "componentWealth" (scoredSpec.componentWealth (1 / 2) [.scored 2, .scored (-2)]) (3 / 4)
  checkEq "evidence" (scoredSpec.evidence [1 / 2, 1 / 4] [.scored 2, .scored 2]) (61 / 32)
  checkEq "evidence over the grid" (scoredSpec.evidence scoredSpec.stakes.components []) 1
  let steps : List Input := [.scored 2, .scored (-2), .scored 2]
  let halvingValue := fun pre => (halving pre).value
  let afterLossValue := fun pre => (afterLoss pre).value
  let rules := hostRule.components.map fun f pre => (f pre).value
  checkEq "componentWealthWith halving" (scoredSpec.componentWealthWith halvingValue steps) (81 / 64)
  checkEq "componentWealthWith after loss" (scoredSpec.componentWealthWith afterLossValue steps) (15 / 16)
  checkEq "componentWealthWith append"
    (scoredSpec.componentWealthWith halvingValue (steps ++ [.scored (-2)])) (1215 / 1024)
  checkEq "evidenceWith host rule" (scoredSpec.evidenceWith rules steps) (141 / 128)
  checkEq "evidenceWith host rule empty prefix" (scoredSpec.evidenceWith rules []) 1
  checkEq "evidenceWith over the grid rules"
    (scoredSpec.evidenceWith scoredSpec.stakes.rules steps) (581 / 512)
  checkEq "evidenceWith over the grid rules is evidence"
    (scoredSpec.evidenceWith scoredSpec.stakes.rules steps)
    (scoredSpec.evidence scoredSpec.stakes.components steps)
  checkEq "evidenceWith over the predictable rules"
    (scoredSpec.evidenceWith (StakePolicy.predictable "host" digest0).rules steps) 0
  checkEq "decide continue" (scoredSpec.decide 10 10 []) .continue
  checkEq "decide below window" (scoredSpec.decide 9 20 []) .continue
  checkEq "decide rejectNull" (scoredSpec.decide 10 20 []) .rejectNull
  checkEq "decide vetoed" (scoredSpec.decide 10 20 [⟨"c1", false, digest0⟩]) (.vetoed ["c1"])
  checkEq "decide exhausted" (scoredSpec.decide 100 1 []) .exhausted
  let v : Valuation Int :=
    { digest := digest0, value := fun n => n,
      excludeAtEnrollment := fun d => if d.attributes.isEmpty then some "empty" else none,
      excludeByBaseline := fun d => if d < 0 then some "negative" else none }
  checkEq "raw paired score" (pairedScore v 1 3) 2
  checkEq "paired score with clipped arms" (clippedPairedScore 2 v 1 3) 1
  checkEq "exclude at enrollment" (v.excludeAtEnrollment ⟨[]⟩) (some "empty")
  checkEq "admit at enrollment" (v.excludeAtEnrollment ⟨[("k", "v")]⟩) none
  checkEq "exclude by baseline" (v.excludeByBaseline (-1)) (some "negative")
  checkEq "admit by baseline" (v.excludeByBaseline 1) none

def tests : Check Unit := do
  validationTests
  selectionTests
  propensityTests
  stakeTests
  evaluationTests

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "spec tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
