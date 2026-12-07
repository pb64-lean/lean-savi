import Savi.Core.Basic
import Savi.Core.Rat

/-!
# The study specification

Selection, allocation, exclusion scopes and rules, conditions, stake
policies, identifiers, the study specification, its validity as a
proposition, and the decidable check that agrees with it.
-/

namespace Savi

/-- Selection of enrolled units for scoring, decided by the enrollment
ticket. -/
inductive Selection
  /-- Every enrolled unit is selected. -/
  | all
  /-- A unit is selected exactly when its ticket is below `p · 2^53`. A
  valid specification has `0 < p ≤ 1`. -/
  | ratio (p : Rat)
deriving DecidableEq, Repr

/-- The assignment policy of a comparative design. The floor keeps every
propensity inside `[floor, 1 - floor]`, which the inverse-propensity weights
require. -/
inductive Allocation
  /-- The candidate arm is assigned with the propensity `propensity` derives
  from the given value: the least `k / 2^53` at or above it, kept strictly
  between `0` and `1`. -/
  | fixed (candidate : Rat)
  /-- The propensity of the candidate arm follows the evidence, inside
  `[floor, 1 - floor]`. -/
  | adaptive (floor : Rat)
deriving DecidableEq, Repr

/-- What an exclusion rule may read; the host's rule has a type that enforces
the scope. -/
inductive ExclusionScope
  /-- Data known at enrollment, before any outcome exists. -/
  | enrollment
  /-- The baseline arm's outcome only (paired design), read as the stored
  clipped score of that outcome. -/
  | baselineOutcome
deriving DecidableEq, Repr

/-- A registered exclusion rule: its name and what it may read. -/
structure ExclusionRule where
  /-- The name of the rule, recorded with every exclusion it makes. -/
  name : String
  /-- What the rule may read. -/
  scope : ExclusionScope
deriving DecidableEq, Repr

/-- A registered condition: a named external predicate whose verdict the
host submits at each evaluation. -/
structure Condition where
  /-- The name of the condition, matched by the verdicts. -/
  name : String
  /-- The finite predicate in the host's words. -/
  statement : String
deriving DecidableEq, Repr

/-- A constant grid uses dyadic stakes. A predictable policy uses the host's
`StakeRule`, whose components each return a `Stake` in `[0, 1]` for every
accepted prefix. -/
inductive StakePolicy
  /-- A fixed grid of constant dyadic stakes: one component `2^(-e)` per
  exponent. -/
  | constantGrid (exponents : List Nat)
  /-- A host policy whose stake at step `n` is a function of the accepted
  prefix of length `n - 1`, identified by name and digest. The host supplies
  the policy's stake rules in-process at registration as a `StakeRule` with
  this digest. -/
  | predictable (name : String) (digest : Digest)
deriving DecidableEq, Repr

/-- The stake components of a policy: one component `2^(-e)` per exponent of
a constant grid. A predictable policy's stake at each step is a function of
the accepted prefix before it, not a constant, so its list is empty. That
empty list is not the policy's stakes, and the evidence over `[]` is `0`;
the stakes of a predictable policy are the host's `StakeRule`. -/
def StakePolicy.components : StakePolicy → List Rat
  | .constantGrid exponents => exponents.map fun e => 1 / 2 ^ e
  | .predictable _ _ => []

/-- The stake rules of a policy: for a constant grid, one constant rule per
component, giving that component's stake at every step; for a predictable
policy, `[]`, as for `components`, since its rules are the host's
`StakeRule`. -/
def StakePolicy.rules (policy : StakePolicy) : List (List Input → Rat) :=
  policy.components.map fun stake => fun _ => stake

/-- Every component of a stake policy lies in `(0, 1]`. -/
theorem StakePolicy.mem_components {policy : StakePolicy} {stake : Rat}
    (h : stake ∈ policy.components) : 0 < stake ∧ stake ≤ 1 := by
  cases policy with
  | constantGrid exponents =>
    simp only [components, List.mem_map] at h
    obtain ⟨e, _, rfl⟩ := h
    have hpow : (1 : Rat) ≤ 2 ^ e := by
      have h2 : ((1 : Nat) : Rat) ≤ ((2 ^ e : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
      simpa using h2
    have hpos : (0 : Rat) < 2 ^ e := by grind
    constructor
    · rw [Rat.lt_div_iff hpos]
      grind
    · rw [Savi.Rational.div_le_iff hpos]
      grind
  | predictable _ _ => simp [components] at h

/-- The identity of an error budget account. -/
structure AccountId where
  /-- The account's text identity. -/
  value : String
deriving DecidableEq, Repr

/-- The identity of a registered study: canonical text the runtime draws
from its tickets at registration. -/
structure StudyId where
  /-- The study's text identity. -/
  value : String
deriving DecidableEq, Repr

/-- The host's identity of a unit. -/
structure UnitId where
  /-- The unit's text identity. -/
  value : String
deriving DecidableEq, Repr

/-- The specification of one study, immutable after registration. -/
structure StudySpec where
  /-- How e-factors arise. -/
  design : Design
  /-- Scores are clipped to `[-bound, bound]`; unused by `direct`. -/
  bound : Rat
  /-- The null: the conditional mean of the clipped score is at most
  `margin`. -/
  margin : Rat
  /-- `0 < alpha < 1`; the rejection threshold is `1 / alpha`. -/
  alpha : Rat
  /-- Rejection is allowed only from this prefix length. -/
  minAdmitted : Nat
  /-- Exhaustion applies at or above this prefix length. If the prefix has
  reached the minimum and evidence reaches the threshold, rejection or veto
  takes priority even above this maximum. -/
  maxAdmitted : Nat
  /-- The stake policy. -/
  stakes : StakePolicy
  /-- The selection of enrolled units for scoring. -/
  selection : Selection
  /-- The assignment policy: required by `assigned`, optional for `paired`. -/
  allocation : Option Allocation
  /-- The registered exclusion rules. -/
  exclusions : List ExclusionRule
  /-- The registered conditions. -/
  conditions : List Condition
  /-- The identity of the host's score or e-factor function. -/
  scoreDigest : Digest
  /-- The error budget account the study charges, if any. -/
  budgetAccount : Option AccountId
deriving DecidableEq, Repr

/-- Validity of a study specification. -/
structure StudySpec.Valid (s : StudySpec) : Prop where
  /-- `alpha` lies strictly between `0` and `1`. -/
  alpha : 0 < s.alpha ∧ s.alpha < 1
  /-- Unless the design is `direct`, the bound is positive and the margin
  lies in `[0, bound)`. -/
  bound : s.design = .direct ∨ (0 < s.bound ∧ 0 ≤ s.margin ∧ s.margin < s.bound)
  /-- The window `[minAdmitted, maxAdmitted]` starts after the empty prefix
  and is nonempty. -/
  window : 0 < s.minAdmitted ∧ s.minAdmitted ≤ s.maxAdmitted
  /-- The `assigned` design has an allocation. -/
  allocation : s.design = .assigned → s.allocation.isSome
  /-- An adaptive floor lies strictly between `0` and `1 / 2`. -/
  floor : ∀ f, s.allocation = some (.adaptive f) → 0 < f ∧ f < 1 / 2
  /-- Condition names are distinct, and so are exclusion rule names. -/
  names : (s.conditions.map Condition.name).Nodup ∧ (s.exclusions.map ExclusionRule.name).Nodup
  /-- A fixed allocation lies strictly between `0` and `1`. -/
  fixed : ∀ c, s.allocation = some (.fixed c) → 0 < c ∧ c < 1
  /-- A selection ratio lies in `(0, 1]`. -/
  selection : ∀ p, s.selection = .ratio p → 0 < p ∧ p ≤ 1
  /-- A constant grid has at least one exponent. -/
  stakes : ∀ exponents, s.stakes = .constantGrid exponents → exponents ≠ []
  /-- The `assigned` design selects every enrolled unit. -/
  assignedSelection : s.design = .assigned → s.selection = .all

/-- A valid specification with a constant grid has at least one stake
component. -/
theorem StudySpec.components_ne_nil {s : StudySpec} (hs : s.Valid) {exponents : List Nat}
    (h : s.stakes = .constantGrid exponents) : s.stakes.components ≠ [] := by
  rw [h]
  simp only [StakePolicy.components, ne_eq, List.map_eq_nil_iff]
  exact hs.stakes exponents h

/-- Whether every adaptive floor of an allocation lies strictly between `0`
and `1 / 2` is decided by inspecting the allocation. -/
instance Allocation.decidableFloor (a : Option Allocation) :
    Decidable (∀ f, a = some (.adaptive f) → 0 < f ∧ f < 1 / 2) :=
  match a with
  | some (.adaptive f) =>
    if h : 0 < f ∧ f < 1 / 2 then isTrue (fun _ hf => by cases hf; exact h)
    else isFalse (fun H => h (H f rfl))
  | some (.fixed _) => isTrue (fun _ hf => nomatch hf)
  | none => isTrue (fun _ hf => nomatch hf)

/-- Whether every fixed propensity of an allocation lies strictly between `0`
and `1` is decided by inspecting the allocation. -/
instance Allocation.decidableFixed (a : Option Allocation) :
    Decidable (∀ c, a = some (.fixed c) → 0 < c ∧ c < 1) :=
  match a with
  | some (.fixed c) =>
    if h : 0 < c ∧ c < 1 then isTrue (fun _ hc => by cases hc; exact h)
    else isFalse (fun H => h (H c rfl))
  | some (.adaptive _) => isTrue (fun _ hc => nomatch hc)
  | none => isTrue (fun _ hc => nomatch hc)

/-- Whether every ratio of a selection lies in `(0, 1]` is decided by
inspecting the selection. -/
instance Selection.decidableRatio (sel : Selection) :
    Decidable (∀ p, sel = .ratio p → 0 < p ∧ p ≤ 1) :=
  match sel with
  | .ratio p =>
    if h : 0 < p ∧ p ≤ 1 then isTrue (fun _ hp => by cases hp; exact h)
    else isFalse (fun H => h (H p rfl))
  | .all => isTrue (fun _ hp => nomatch hp)

/-- Whether every constant grid of a stake policy is nonempty is decided by
inspecting the policy. -/
instance StakePolicy.decidableGrid (policy : StakePolicy) :
    Decidable (∀ exponents, policy = .constantGrid exponents → exponents ≠ []) :=
  match policy with
  | .constantGrid exponents =>
    if h : exponents = [] then isFalse (fun H => H exponents rfl h)
    else isTrue (fun _ he => by cases he; exact h)
  | .predictable _ _ => isTrue (fun _ he => nomatch he)

namespace Validation

/-- Succeeds when the decidable `p` holds and fails with `reason`
otherwise. -/
def ensure (p : Prop) [Decidable p] (reason : String) : Except String Unit :=
  if p then .ok () else .error reason

/-- `ensure` succeeds exactly when its proposition holds. -/
theorem ensure_ok_iff (p : Prop) [Decidable p] (reason : String) :
    ensure p reason = .ok () ↔ p := by
  unfold ensure
  split <;> simp [*]

/-- A check followed by another succeeds exactly when both succeed. -/
theorem bind_ok_iff (x y : Except String Unit) :
    (x >>= fun _ => y) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x with
  | ok u =>
    cases u
    simp [Bind.bind, Except.bind]
  | error e => simp [Bind.bind, Except.bind]

end Validation

/-- The decidable check of validity: succeeds exactly when the specification
is valid (`validate_ok_iff_valid`), and otherwise names the first failing
requirement. -/
def StudySpec.validate (s : StudySpec) : Except String Unit := do
  Validation.ensure (0 < s.alpha ∧ s.alpha < 1)
    "alpha must lie strictly between 0 and 1"
  Validation.ensure (s.design = .direct ∨ (0 < s.bound ∧ 0 ≤ s.margin ∧ s.margin < s.bound))
    "a score design needs 0 < bound and 0 ≤ margin < bound"
  Validation.ensure (0 < s.minAdmitted ∧ s.minAdmitted ≤ s.maxAdmitted)
    "the window needs 0 < minAdmitted ≤ maxAdmitted"
  Validation.ensure (s.design = .assigned → s.allocation.isSome)
    "the assigned design needs an allocation"
  Validation.ensure (∀ f, s.allocation = some (.adaptive f) → 0 < f ∧ f < 1 / 2)
    "an adaptive floor must lie strictly between 0 and 1/2"
  Validation.ensure
    ((s.conditions.map Condition.name).Nodup ∧ (s.exclusions.map ExclusionRule.name).Nodup)
    "condition names and exclusion rule names must be distinct"
  Validation.ensure (∀ c, s.allocation = some (.fixed c) → 0 < c ∧ c < 1)
    "a fixed propensity must lie strictly between 0 and 1"
  Validation.ensure (∀ p, s.selection = .ratio p → 0 < p ∧ p ≤ 1)
    "a selection ratio must lie in (0, 1]"
  Validation.ensure (∀ exponents, s.stakes = .constantGrid exponents → exponents ≠ [])
    "a constant grid needs at least one exponent"
  Validation.ensure (s.design = .assigned → s.selection = .all)
    "the assigned design selects every enrolled unit"

/-- The check succeeds exactly when the specification is valid. -/
theorem validate_ok_iff_valid (s : StudySpec) : s.validate = .ok () ↔ s.Valid := by
  simp only [StudySpec.validate, Validation.bind_ok_iff, Validation.ensure_ok_iff]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · intro h
    exact ⟨h.alpha, h.bound, h.window, h.allocation, h.floor, h.names, h.fixed, h.selection,
      h.stakes, h.assignedSelection⟩

/-- Validity is decided by running the check. -/
instance StudySpec.decidableValid (s : StudySpec) : Decidable s.Valid :=
  match h : s.validate with
  | .ok () => isTrue ((validate_ok_iff_valid s).mp h)
  | .error _ => isFalse fun hv => by
      have hok := (validate_ok_iff_valid s).mpr hv
      rw [h] at hok
      cases hok

end Savi
