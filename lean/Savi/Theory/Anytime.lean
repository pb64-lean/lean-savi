import Savi.Theory.Basic
import Savi.Theory.EFactor
import Savi.Theory.Martingale
import Savi.Theory.Ville

/-!
# Anytime Type I control and the error budget

Under the e-factor null of every stake component, the evidence process of an
input process under the constant grid is a nonnegative supermartingale
starting at one, so by Ville's inequality it reaches the rejection threshold
`1 / alpha` at some prefix length with probability at most `alpha`. Rejecting
the null requires the evidence to reach the threshold, so the probability of
ever rejecting is at most `alpha`, whatever verdicts the host submits. The
guarantee is stated once over an arbitrary input process and instantiated at
the inputs of each design, and stated again over stake rules in place of the
constant grid. Summed over the studies charged to one account, the expected
number of false rejections is at most the sum of their `alpha`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The crossing set -/

/-- The outcomes on which the evidence process of an input process reaches
the rejection threshold at some prefix length. -/
def crossingSet (s : StudySpec) (X : ℕ → Ω → Input) : Set Ω :=
  {ω | ∃ n, s.threshold ≤ evidenceProcessOf s X n ω}

/-- Rejecting the null at some prefix length requires the evidence to reach
the rejection threshold at that length: the rejection set is contained in
the crossing set. -/
theorem rejectionSet_subset_crossingSet (s : StudySpec) (X : ℕ → Ω → Input)
    (V : ℕ → Ω → List Verdict) : rejectionSet s X V ⊆ crossingSet s X := by
  intro ω hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  have h := (s.rejectNull_implies_window n _ _ hn).2
  rw [evidenceProcessOf_eq_cast, ← threshold_cast]
  exact Rat.cast_le.mpr h

/-! ### The evidence process and the crossing set under stake rules -/

/-- The evidence process of an input process under stake rules: the mean
over the rules of the wealth of the e-factor sequence of the process whose
stake after `i` admissions is the rule applied to the accepted prefix of
length `i`. The evidence process under the constant grid is its instance at
the constant rules of the grid (`evidenceProcessOf_eq_evidenceProcessWith`). -/
def evidenceProcessWith (s : StudySpec) (rules : List (List Input → ℚ)) (X : ℕ → Ω → Input) :
    ℕ → Ω → ℝ :=
  mixture rules fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)

/-- The evidence process under stake rules at `n` is the evidence under the
rules over the accepted prefix of length `n`, cast to the reals. -/
theorem evidenceProcessWith_eq_cast (s : StudySpec) (rules : List (List Input → ℚ))
    (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) :
    evidenceProcessWith s rules X n ω = ((s.evidenceWith rules (prefixOf X n ω) : ℚ) : ℝ) :=
  (evidenceWith_prefixOf_cast s rules X n ω).symm

/-- The evidence process under the constant grid of the study is the
evidence process under the constant rules of the grid
(`StudySpec.evidenceWith_const`). -/
theorem evidenceProcessOf_eq_evidenceProcessWith (s : StudySpec) (X : ℕ → Ω → Input) :
    evidenceProcessOf s X = evidenceProcessWith s s.stakes.rules X := by
  funext n ω
  rw [evidenceProcessOf_eq_cast, evidenceProcessWith_eq_cast, StudySpec.evidenceWith_const]

/-- The outcomes on which the evidence process of an input process under
stake rules reaches the rejection threshold at some prefix length. -/
def crossingSetWith (s : StudySpec) (rules : List (List Input → ℚ)) (X : ℕ → Ω → Input) :
    Set Ω :=
  {ω | ∃ n, s.threshold ≤ evidenceProcessWith s rules X n ω}

/-- The crossing set under the constant grid of the study is the crossing
set under the constant rules of the grid. -/
theorem crossingSet_eq_crossingSetWith (s : StudySpec) (X : ℕ → Ω → Input) :
    crossingSet s X = crossingSetWith s s.stakes.rules X := by
  unfold crossingSet crossingSetWith
  rw [evidenceProcessOf_eq_evidenceProcessWith]

/-- Rejecting the null at some prefix length under stake rules requires the
evidence under the rules to reach the rejection threshold at that length:
the rejection set under the rules is contained in the crossing set under
them. -/
theorem rejectionSetWith_subset_crossingSetWith (s : StudySpec) (rules : List (List Input → ℚ))
    (X : ℕ → Ω → Input) (V : ℕ → Ω → List Verdict) :
    rejectionSetWith s rules X V ⊆ crossingSetWith s rules X := by
  intro ω hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  have h := (s.rejectNull_implies_window n _ _ hn).2
  rw [evidenceProcessWith_eq_cast, ← threshold_cast]
  exact Rat.cast_le.mpr h

/-! ### Measurability of the evidence process and of the rejection set -/

/-- The mean over the components of processes each measurable at `n` is
measurable at `n`. -/
theorem mixture_measurable {m : MeasurableSpace Ω} {ι : Type*} {components : List ι}
    {W : ι → ℕ → Ω → ℝ} {n : ℕ} (h : ∀ i ∈ components, Measurable[m] (W i n)) :
    Measurable[m] (mixture components W n) := by
  unfold mixture
  refine Measurable.div_const (f := fun ω => (components.map fun i => W i n ω).sum) ?_ _
  induction components with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact measurable_const
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- Under the e-factor null of every stake component, the evidence process of
an input process after `n` admissions is measurable at time `n`. -/
theorem evidenceProcessOf_measurable {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {X : ℕ → Ω → Input}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeqOf s (fun _ _ => stake) X)) (n : ℕ) :
    Measurable[F n] (evidenceProcessOf s X n) := by
  unfold evidenceProcessOf
  exact mixture_measurable fun stake hmem =>
    (wealth_stronglyMeasurable (hnull stake hmem).stronglyMeasurable n).measurable

/-- Under the e-factor null of every stake component, the evidence process of
a score design after `n` admissions is measurable at time `n`. -/
theorem evidenceProcess_measurable {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {D : ℕ → Ω → ℚ}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeq s (fun _ _ => stake) D)) (n : ℕ) :
    Measurable[F n] (evidenceProcess s D n) :=
  evidenceProcessOf_measurable (X := scoredInputs D) hnull n

/-- Under the e-factor null of every stake component, the crossing set of an
input process is measurable. -/
theorem measurableSet_crossingSet {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {X : ℕ → Ω → Input}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeqOf s (fun _ _ => stake) X)) :
    MeasurableSet (crossingSet s X) := by
  unfold crossingSet
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
    ((evidenceProcessOf_measurable hnull n).mono (F.le n) le_rfl)

/-- Under the e-factor null of every stake component over an input process,
and when at every prefix length the event that every submitted verdict holds
is measurable, the rejection set is measurable: it is the union over the
lengths of the events that the length has reached the registered minimum,
the evidence reaches the threshold, and every verdict holds. -/
theorem measurableSet_rejectionSet {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {X : ℕ → Ω → Input}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeqOf s (fun _ _ => stake) X))
    {V : ℕ → Ω → List Verdict} (hV : ∀ n, MeasurableSet {ω | ∀ x ∈ V n ω, x.holds = true}) :
    MeasurableSet (rejectionSet s X V) := by
  have hset : rejectionSet s X V = ⋃ n, ({_ω | s.minAdmitted ≤ n} ∩
      {ω | s.threshold ≤ evidenceProcessOf s X n ω} ∩ {ω | ∀ x ∈ V n ω, x.holds = true}) := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨⟨hmin, hev⟩, hall⟩ := (decide_rejectNull_iff _ _ _ _ _ _).mp hn
      refine ⟨n, ⟨hmin, ?_⟩, hall⟩
      show s.threshold ≤ evidenceProcessOf s X n ω
      rw [evidenceProcessOf_eq_cast, ← threshold_cast]
      exact Rat.cast_le.mpr hev
    · rintro ⟨n, ⟨hmin, hev⟩, hall⟩
      refine ⟨n, (decide_rejectNull_iff _ _ _ _ _ _).mpr ⟨⟨hmin, ?_⟩, hall⟩⟩
      have hev' : s.threshold ≤ evidenceProcessOf s X n ω := hev
      rw [evidenceProcessOf_eq_cast, ← threshold_cast] at hev'
      exact Rat.cast_le.mp hev'
  rw [hset]
  exact MeasurableSet.iUnion fun n => ((MeasurableSet.const _).inter (measurableSet_le
    measurable_const ((evidenceProcessOf_measurable hnull n).mono (F.le n) le_rfl))).inter (hV n)

/-- Under the e-factor null of every rule, each rule's stake at a step being
the rule applied to the accepted prefix before the step, the evidence process
of an input process under the rules after `n` admissions is measurable at
time `n`. -/
theorem evidenceProcessWith_measurable {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {rules : List (List Input → ℚ)} {X : ℕ → Ω → Input}
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) (n : ℕ) :
    Measurable[F n] (evidenceProcessWith s rules X n) := by
  unfold evidenceProcessWith
  exact mixture_measurable fun rule hmem =>
    (wealth_stronglyMeasurable (hnull rule hmem).stronglyMeasurable n).measurable

/-- Under the e-factor null of every rule, the crossing set of an input
process under the rules is measurable. -/
theorem measurableSet_crossingSetWith {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {rules : List (List Input → ℚ)} {X : ℕ → Ω → Input}
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) :
    MeasurableSet (crossingSetWith s rules X) := by
  unfold crossingSetWith
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
    ((evidenceProcessWith_measurable hnull n).mono (F.le n) le_rfl)

/-- Under the e-factor null of every rule over an input process, and when at
every prefix length the event that every submitted verdict holds is
measurable, the rejection set under the rules is measurable: it is the union
over the lengths of the events that the length has reached the registered
minimum, the evidence under the rules reaches the threshold, and every
verdict holds. -/
theorem measurableSet_rejectionSetWith {μ : Measure Ω} {F : Filtration ℕ mΩ} {s : StudySpec}
    {rules : List (List Input → ℚ)} {X : ℕ → Ω → Input}
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X))
    {V : ℕ → Ω → List Verdict} (hV : ∀ n, MeasurableSet {ω | ∀ x ∈ V n ω, x.holds = true}) :
    MeasurableSet (rejectionSetWith s rules X V) := by
  have hset : rejectionSetWith s rules X V = ⋃ n, ({_ω | s.minAdmitted ≤ n} ∩
      {ω | s.threshold ≤ evidenceProcessWith s rules X n ω} ∩
        {ω | ∀ x ∈ V n ω, x.holds = true}) := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨⟨hmin, hev⟩, hall⟩ := (decide_rejectNull_iff _ _ _ _ _ _).mp hn
      refine ⟨n, ⟨hmin, ?_⟩, hall⟩
      show s.threshold ≤ evidenceProcessWith s rules X n ω
      rw [evidenceProcessWith_eq_cast, ← threshold_cast]
      exact Rat.cast_le.mpr hev
    · rintro ⟨n, ⟨hmin, hev⟩, hall⟩
      refine ⟨n, (decide_rejectNull_iff _ _ _ _ _ _).mpr ⟨⟨hmin, ?_⟩, hall⟩⟩
      have hev' : s.threshold ≤ evidenceProcessWith s rules X n ω := hev
      rw [evidenceProcessWith_eq_cast, ← threshold_cast] at hev'
      exact Rat.cast_le.mp hev'
  rw [hset]
  exact MeasurableSet.iUnion fun n => ((MeasurableSet.const _).inter (measurableSet_le
    measurable_const ((evidenceProcessWith_measurable hnull n).mono (F.le n) le_rfl))).inter (hV n)

/-! ### The probability of crossing -/

/-- Under a valid specification, the mean over a list of components, stakes
or stake rules, of nonnegative supermartingale component processes starting
at one reaches the rejection threshold at some prefix length with probability
at most `alpha`. For the empty list the mean is zero, which never reaches the
positive threshold; otherwise the mean is a supermartingale
(`mean_supermartingale`) and Ville's inequality at the level `1 / alpha`
gives the bound. -/
theorem measure_mean_crossing_le {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) {ι : Type*} {components : List ι} {W : ι → ℕ → Ω → ℝ}
    (hsup : ∀ i ∈ components, Supermartingale (W i) F μ)
    (h0 : ∀ i ∈ components, ∀ ω, W i 0 ω = 1)
    (hnn : ∀ i ∈ components, ∀ n ω, 0 ≤ W i n ω) :
    μ {ω | ∃ n, s.threshold ≤ mixture components W n ω} ≤ ENNReal.ofReal s.alpha := by
  have hα : (0 : ℝ) < s.alpha := by exact_mod_cast hs.alpha.1
  have hthr : 0 < s.threshold := one_div_pos.mpr hα
  by_cases hne : components = []
  · have hzero : ∀ n ω, mixture components W n ω = 0 := fun n ω => by
      simp [mixture, hne]
    have hempty : {ω | ∃ n, s.threshold ≤ mixture components W n ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro n
      rw [hzero n ω]
      exact hthr
    rw [hempty, measure_empty]
    exact zero_le
  · have h := mixture_crossing_le hne (mean_supermartingale hsup) h0 hnn hthr
    have hinv : 1 / s.threshold = (s.alpha : ℝ) := by
      rw [StudySpec.threshold, one_div_one_div]
    rw [hinv] at h
    exact h

/-- Under a valid specification and the e-factor null of every stake
component, the evidence process of an input process reaches the rejection
threshold at some prefix length with probability at most `alpha`: for a
predictable policy the grid has no components and the evidence over it is
zero, which never reaches the positive threshold, and for a constant grid the
evidence process is the mean of the component wealths, each a nonnegative
supermartingale starting at one. -/
theorem measure_crossingSet_le {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) {X : ℕ → Ω → Input}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeqOf s (fun _ _ => stake) X)) :
    μ (crossingSet s X) ≤ ENNReal.ofReal s.alpha :=
  measure_mean_crossing_le hs (W := fun stake => wealth (efactorSeqOf s (fun _ _ => stake) X))
    (fun stake hmem => product_supermartingale (hnull stake hmem))
    (fun _ _ ω => wealth_zero _ ω)
    (fun stake hmem n ω => wealth_nonneg (hnull stake hmem).nonneg n ω)

/-- Under a valid specification and the e-factor null of every rule, the
evidence process of an input process under the rules reaches the rejection
threshold at some prefix length with probability at most `alpha`: the
evidence under the rules is the mean of the component wealths, each a
nonnegative supermartingale starting at one, and under no rule it is zero,
which never reaches the positive threshold. -/
theorem measure_crossingSetWith_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) {rules : List (List Input → ℚ)}
    {X : ℕ → Ω → Input}
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (crossingSetWith s rules X) ≤ ENNReal.ofReal s.alpha := by
  show μ {ω | ∃ n, s.threshold ≤
      mixture rules (fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X))
        n ω} ≤ ENNReal.ofReal s.alpha
  exact measure_mean_crossing_le (ι := List Input → ℚ) (components := rules)
    (W := fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) hs
    (fun rule hmem => product_supermartingale (hnull rule hmem))
    (fun _ _ ω => wealth_zero _ ω)
    (fun rule hmem n ω => wealth_nonneg (hnull rule hmem).nonneg n ω)

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Anytime Type I control: under a valid specification and the e-factor null
of the e-factor sequence of every stake component of the constant grid over
an input process, the decision on the evidence over the accepted prefix of
that process is `rejectNull` at some prefix length on a set of outer measure
at most `alpha`. The verdict process may be non-measurable. The rejection set
is contained in the measurable crossing set (`Theory.measurableSet_crossingSet`),
whose probability Ville's inequality bounds. The e-factor null of every
component is the modeling assumption.
The inputs of each design instantiate it: `anytime_typeI_le_score`,
`anytime_typeI_le_paired`, `anytime_typeI_le_assigned` and
`anytime_typeI_le_direct`. For a predictable policy the constant grid has no
components, the evidence over it is `0` and the set is empty, so this
statement is vacuous for such a policy; its guarantee is
`anytime_typeI_le_rules`, which states the bound over stake rules in place of
the constant grid. -/
theorem anytime_typeI_le {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) {X : ℕ → Ω → Input}
    (hnull : ∀ stake ∈ s.stakes.components,
      EFactorNull μ F (efactorSeqOf s (fun _ _ => stake) X))
    (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components (prefixOf X n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  (measure_mono (rejectionSet_subset_crossingSet s X verdicts)).trans
    (measure_crossingSet_le hs hnull)

/-- Anytime Type I control for a scored design: under a valid specification
whose design is not `direct` and the score null, the decision on the evidence
over the accepted prefix of the scored inputs is `rejectNull` at some prefix
length with probability at most `alpha`, whatever verdicts the host submits.
The score null is the modeling assumption; every component of the constant
grid is a constant stake in `(0, 1]`, so its betting sequence satisfies the
e-factor null (`betFactor_efactorNull`) and `anytime_typeI_le` applies. -/
theorem anytime_typeI_le_score {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {D : ℕ → Ω → ℚ} (hnull : ScoreNull μ F s D) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components (prefixInputs D n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le hs (X := scoredInputs D) (fun stake hmem =>
    betFactor_efactorNull hs hdesign hnull (Λ := fun _ _ => stake) fun _ =>
      ⟨measurable_const, fun _ => ⟨(StakePolicy.mem_components hmem).1.le,
        (StakePolicy.mem_components hmem).2⟩⟩) verdicts

/-- Anytime Type I control for a paired design: under a valid specification
whose design is not `direct` and the score null of the paired score process
`D`, the decision on the evidence over the accepted prefix of the paired
inputs is `rejectNull` at some prefix length with probability at most
`alpha`, whatever verdicts the host submits. The paired score of a unit is
what the runtime stores as its paired input: the candidate outcome's stored
clipped score minus the baseline outcome's, which the bet clips once more
(`inputOf` of the Runtime layer). The score null of that process is the
modeling assumption: the conditional mean given the past of the clipped
difference `clip bound (D (n + 1))` is at most the margin. A null on the
unclipped difference `D (n + 1)` itself does not imply it, because clipping
a signed difference is not monotone in the mean: with bound `1` and margin
`0`, a difference of `-2` with probability `2/5` and `1` with probability
`3/5` has mean `-1/5`, while its clip has mean `1/5`. A paired input has the
e-factor of the scored input carrying the same score, so the proof is that
of `anytime_typeI_le_score`. -/
theorem anytime_typeI_le_paired {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {D : ℕ → Ω → ℚ} (hnull : ScoreNull μ F s D) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components (prefixOf (pairedInputs D) n ω))
        (verdicts n ω) = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le hs (X := pairedInputs D) (fun stake hmem =>
    betFactor_efactorNull hs hdesign hnull (Λ := fun _ _ => stake) fun _ =>
      ⟨measurable_const, fun _ => ⟨(StakePolicy.mem_components hmem).1.le,
        (StakePolicy.mem_components hmem).2⟩⟩) verdicts

/-- Anytime Type I control for the assigned design: under a valid
specification of the `assigned` design, exogenous assignment with
propensities in `[f, 1 - f]` for a positive `f`, and the counterfactual null,
the decision on the evidence over the accepted prefix of the assigned inputs,
each carrying the assigned arm, the propensity recorded at enrollment and the
observed arm's score, is `rejectNull` at some prefix length with probability
at most `alpha`, whatever verdicts the host submits. The exogeneity of
assignment and the counterfactual null are the modeling assumptions. For
fixed and adaptive allocations, `propensitiesOnGrid`
(`sql/queries/check_propensities_on_grid.sql`) checks that every recorded
propensity equals `k / 2^53` with `0 < k < 2^53`, which gives the floor
`f = 1 / 2^53` on both arms. The floor for future propensities is a
modeling assumption. Every component of the constant grid is a
constant stake in `(0, 1]`, so the e-factor sequence of the assigned design
at it satisfies the e-factor null (`ipw_efactorNull`) and `anytime_typeI_le`
applies. -/
theorem anytime_typeI_le_assigned {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P : ℕ → Ω → ℚ} {Yc Yb : ℕ → Ω → ℚ}
    (hex : AssignmentExogenous μ F A P Yc Yb)
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : CounterfactualNull μ F s Yc Yb) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components
        (prefixOf (assignedInputs A P (observedScore A Yc Yb)) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le hs (X := assignedInputs A P (observedScore A Yc Yb)) (fun stake hmem =>
    ipw_efactorNull hs hdesign hex hf hfloor hnull (Λ := fun _ _ => stake) fun _ =>
      ⟨measurable_const, fun _ => ⟨(StakePolicy.mem_components hmem).1.le,
        (StakePolicy.mem_components hmem).2⟩⟩) verdicts

/-- Anytime Type I control for constant stakes under the observed assigned null. -/
theorem anytime_typeI_le_assigned_observed {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P Y : ℕ → Ω → ℚ}
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : ObservedAssignedNull μ F s A P Y) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components
        (prefixOf (assignedInputs A P Y) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le hs (X := assignedInputs A P Y) (fun stake hmem =>
    ipw_efactorNull_observed hs hdesign hf hfloor hnull (Λ := fun _ _ => stake) fun _ =>
      ⟨measurable_const, fun _ => ⟨(StakePolicy.mem_components hmem).1.le,
        (StakePolicy.mem_components hmem).2⟩⟩) verdicts

/-- Anytime Type I control for the direct design: under a valid specification
and the e-factor null of the host's e-factor process, the decision on the
evidence over the accepted prefix of the direct inputs is `rejectNull` at
some prefix length with probability at most `alpha`, whatever verdicts the
host submits. The e-factor null of the host's e-factors is the modeling
assumption; every stake component's e-factor sequence over direct inputs is
the host's process, so `anytime_typeI_le` applies. -/
theorem anytime_typeI_le_direct {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) {E : ℕ → Ω → ℚ}
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidence s.stakes.components (prefixOf (directInputs E) n ω))
        (verdicts n ω) = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le hs (X := directInputs E) (fun _ _ => hnull) verdicts

/-- Anytime Type I control under stake rules: under a valid specification and
the e-factor null of the e-factor sequence of every rule over an input
process, each rule's stake at a step being the rule applied to the accepted
prefix before the step, the decision on the evidence under the rules over the
accepted prefix is `rejectNull` at some prefix length on a set of outer
measure at most `alpha`. For arbitrary, potentially non-measurable verdicts,
the rejection set is contained in the measurable crossing set under the
rules (`Theory.measurableSet_crossingSetWith`). This is the statement for
a predictable policy, whose components are the host's stake rules. The
constant grid is the case of constant rules (`StudySpec.evidenceWith_const`).
The e-factor null of every rule is the modeling assumption; the evidence
under the rules is the mean over the rules of the component wealths, each a
nonnegative supermartingale starting at one. -/
theorem anytime_typeI_le_rules {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) {X : ℕ → Ω → Input} {rules : List (List Input → ℚ)}
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X))
    (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules (prefixOf X n ω)) (verdicts n ω) = .rejectNull}
      ≤ ENNReal.ofReal s.alpha :=
  (measure_mono (rejectionSetWith_subset_crossingSetWith s rules X verdicts)).trans
    (measure_crossingSetWith_le hs hnull)

/-- Anytime Type I control for a score design under stake rules: under a
valid specification whose design is not `direct`, the score null, and stake
rules whose stakes lie in `[0, 1]`, the decision on the evidence under the
rules over the accepted prefix of the scored inputs is `rejectNull` at some
prefix length with probability at most `alpha`, whatever verdicts the host
submits. For runtime callers, `D` is the stored clipped score process, so
each rule sees the same scored inputs as the runtime. The score null is a
modeling assumption. The runtime supplies the rule bounds
(`Host.rules?_mem_bounds`). Each rule applied to the accepted prefix before
a step is predictable (`Theory.measurable_comp_prefixInputs`),
so its betting sequence satisfies the e-factor null
(`betFactor_efactorNull`) and `anytime_typeI_le_rules` applies. -/
theorem anytime_typeI_le_score_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {D : ℕ → Ω → ℚ} (hnull : ScoreNull μ F s D) {rules : List (List Input → ℚ)}
    (hrules : ∀ rule ∈ rules, ∀ q, 0 ≤ rule q ∧ rule q ≤ 1) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules (prefixInputs D n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le_rules hs (X := scoredInputs D) (fun rule hmem =>
    betFactor_efactorNull hs hdesign hnull (Λ := fun i ω => rule (prefixInputs D i ω)) fun i =>
      ⟨measurable_comp_prefixInputs hnull.measurable rule i, fun _ => hrules rule hmem _⟩)
    verdicts

/-- Anytime Type I control for a paired design under stake rules: under a
valid specification whose design is not `direct`, the score null of the
paired score process `D`, the stored paired input of each unit as under
`anytime_typeI_le_paired`, and stake rules whose stakes lie in `[0, 1]`, the
decision on the evidence under the rules over the accepted prefix of the
paired inputs is `rejectNull` at some prefix length with probability at most
`alpha`, whatever verdicts the host submits. The score null is a modeling
assumption. The runtime supplies the rule bounds (`Host.rules?_mem_bounds`).
The paired input of every unit is measurable at its admission, so each rule applied to the
accepted prefix before a step is predictable
(`Theory.measurable_comp_prefixOf`), and a paired input has the e-factor of
the scored input carrying the same score, so `betFactor_efactorNull` gives
the per-rule null and `anytime_typeI_le_rules` applies. -/
theorem anytime_typeI_le_paired_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {D : ℕ → Ω → ℚ} (hnull : ScoreNull μ F s D) {rules : List (List Input → ℚ)}
    (hrules : ∀ rule ∈ rules, ∀ q, 0 ≤ rule q ∧ rule q ≤ 1) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules (prefixOf (pairedInputs D) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le_rules hs (X := pairedInputs D) (fun rule hmem =>
    betFactor_efactorNull hs hdesign hnull (Λ := fun i ω => rule (prefixOf (pairedInputs D) i ω))
      fun i => ⟨measurable_comp_prefixOf
        (fun n => measurable_comp_rat (hnull.measurable n) Input.paired) rule i,
        fun _ => hrules rule hmem _⟩) verdicts

/-- Anytime Type I control for the direct design under stake rules: under a
valid specification and the e-factor null of the host's e-factor process, the
decision on the evidence under any stake rules over the accepted prefix of
the direct inputs is `rejectNull` at some prefix length with probability at
most `alpha`, whatever verdicts the host submits. The e-factor null of the
host's e-factors is the modeling assumption; the e-factor sequence over
direct inputs is the host's process at every stake, so no rule is
constrained and `anytime_typeI_le_rules` applies. -/
theorem anytime_typeI_le_direct_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) {E : ℕ → Ω → ℚ}
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) (rules : List (List Input → ℚ))
    (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules (prefixOf (directInputs E) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha :=
  anytime_typeI_le_rules hs (X := directInputs E) (fun _ _ => hnull) verdicts

/-- Anytime Type I control for the assigned design under stake rules: under
the hypotheses of `anytime_typeI_le_assigned` and stake rules whose stakes
lie in `[0, 1]`, the decision on the evidence under the rules over the
accepted prefix of the assigned inputs is `rejectNull` at some prefix length
with probability at most `alpha`, whatever verdicts the host submits. Runtime
callers take `Yc` and `Yb` to be the clipped potential arm scores, so the
observed arm's score in each rule's prefix is the stored clipped score.
Assignment exogeneity and the counterfactual null are modeling assumptions.
The propensity floor is as in `anytime_typeI_le_assigned`, and the runtime
supplies the rule bounds (`Host.rules?_mem_bounds`). Each rule applied to the
accepted prefix before a step is predictable, since the assigned input of
every unit is measurable at its admission (`Theory.assignedInputs_measurable`,
`Theory.measurable_comp_prefixOf`), so the e-factor sequence of the assigned
design at it satisfies the e-factor null (`ipw_efactorNull`) and
`anytime_typeI_le_rules` applies. -/
theorem anytime_typeI_le_assigned_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P : ℕ → Ω → ℚ} {Yc Yb : ℕ → Ω → ℚ}
    (hex : AssignmentExogenous μ F A P Yc Yb)
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : CounterfactualNull μ F s Yc Yb) {rules : List (List Input → ℚ)}
    (hrules : ∀ rule ∈ rules, ∀ q, 0 ≤ rule q ∧ rule q ≤ 1) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules
        (prefixOf (assignedInputs A P (observedScore A Yc Yb)) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha := by
  have hX : ∀ n, Measurable[F (n + 1)] (assignedInputs A P (observedScore A Yc Yb) (n + 1)) :=
    fun n => assignedInputs_measurable (hex.arm_measurable n) (hex.propensity_measurable n)
      (observedScore_measurable (hex.arm_measurable n) (hnull.candidate_measurable n)
        (hnull.baseline_measurable n))
  exact anytime_typeI_le_rules hs (X := assignedInputs A P (observedScore A Yc Yb))
    (fun rule hmem => ipw_efactorNull hs hdesign hex hf hfloor hnull
      (Λ := fun i ω => rule (prefixOf (assignedInputs A P (observedScore A Yc Yb)) i ω)) fun i =>
        ⟨measurable_comp_prefixOf hX rule i, fun _ => hrules rule hmem _⟩) verdicts

/-- Anytime Type I control for predictable stake rules under the observed assigned null. -/
theorem anytime_typeI_le_assigned_observed_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P Y : ℕ → Ω → ℚ}
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : ObservedAssignedNull μ F s A P Y) {rules : List (List Input → ℚ)}
    (hrules : ∀ rule ∈ rules, ∀ q, 0 ≤ rule q ∧ rule q ≤ 1) (verdicts : ℕ → Ω → List Verdict) :
    μ {ω | ∃ n, s.decide n (s.evidenceWith rules
        (prefixOf (assignedInputs A P Y) n ω)) (verdicts n ω)
        = .rejectNull} ≤ ENNReal.ofReal s.alpha := by
  have hX : ∀ n, Measurable[F (n + 1)] (assignedInputs A P Y (n + 1)) :=
    fun n => assignedInputs_measurable (hnull.arm_measurable n) (hnull.propensity_measurable n)
      (hnull.score_measurable n)
  exact anytime_typeI_le_rules hs (X := assignedInputs A P Y)
    (fun rule hmem => ipw_efactorNull_observed hs hdesign hf hfloor hnull
      (Λ := fun i ω => rule (prefixOf (assignedInputs A P Y) i ω)) fun i =>
        ⟨measurable_comp_prefixOf hX rule i, fun _ => hrules rule hmem _⟩) verdicts

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The error budget -/

/-- The number of studies charged to one account whose null holds and on
which the study's event `S i` occurs, as an extended nonnegative real: the
sum over the studies of the indicator of the outcomes on which the study's
null holds and its event occurs. The dominating counts of the error budget
are its instances at the crossing sets of the studies, under the constant
grids (`falseCrossingCount`) and under stake rules
(`falseCrossingCountWith`). -/
def falseEventCount (studies : List StudySpec) (NullHolds : Fin studies.length → Prop)
    (S : Fin studies.length → Set Ω) (ω : Ω) : ENNReal :=
  ∑ i, ({_ω | NullHolds i} ∩ S i).indicator 1 ω

/-- When the event of every study whose null holds is measurable, the number
of studies whose null holds and whose event occurs is measurable. -/
theorem falseEventCount_measurable {studies : List StudySpec}
    {NullHolds : Fin studies.length → Prop} {S : Fin studies.length → Set Ω}
    (hS : ∀ i, NullHolds i → MeasurableSet (S i)) :
    Measurable (falseEventCount studies NullHolds S) := by
  classical
  unfold falseEventCount
  refine Finset.measurable_sum _ fun i _ => measurable_const.indicator ?_
  by_cases h : NullHolds i
  · simp only [h, Set.ofPred_true, Set.univ_inter]
    exact hS i h
  · simp only [h, Set.ofPred_false, Set.empty_inter]
    exact MeasurableSet.empty

/-- The number of studies whose null holds and whose event `R i` occurs, a
real, is at every outcome at most the number of studies whose null holds and
whose event `S i` occurs, as an extended nonnegative real, when each `R i`
is contained in `S i`. -/
theorem ofReal_sum_indicator_le_falseEventCount {studies : List StudySpec}
    {NullHolds : Fin studies.length → Prop} {R S : Fin studies.length → Set Ω}
    (hRS : ∀ i, R i ⊆ S i) (ω : Ω) :
    ENNReal.ofReal (∑ i, ({_ω | NullHolds i} ∩ R i).indicator (1 : Ω → ℝ) ω) ≤
      falseEventCount studies NullHolds S ω := by
  classical
  have hreal : ∑ i, ({_ω | NullHolds i} ∩ R i).indicator (1 : Ω → ℝ) ω ≤
      ∑ i, ({_ω | NullHolds i} ∩ S i).indicator (1 : Ω → ℝ) ω :=
    Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset
      (Set.inter_subset_inter_right _ (hRS i)) (fun _ => zero_le_one) ω
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  unfold falseEventCount
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i =>
    ({_ω | NullHolds i} ∩ S i).indicator (1 : Ω → ℝ) ω)
    fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- Under a valid specification of every study, on a probability measure,
when the event of every study whose null holds is measurable and has
probability at most the study's `alpha`, the integral of the number of
studies whose null holds and whose event occurs is at most the sum of the
`alpha`. -/
theorem lintegral_falseEventCount_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {studies : List StudySpec} {NullHolds : Fin studies.length → Prop}
    {S : Fin studies.length → Set Ω} (hvalid : ∀ i, (studies.get i).Valid)
    (hS : ∀ i, NullHolds i → MeasurableSet (S i))
    (hle : ∀ i, NullHolds i → μ (S i) ≤ ENNReal.ofReal ((studies.get i).alpha : ℝ)) :
    ∫⁻ ω, falseEventCount studies NullHolds S ω ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) := by
  classical
  -- per study, the outcomes on which its null holds and its event occurs
  let T : Fin studies.length → Set Ω := fun i => {_ω | NullHolds i} ∩ S i
  have hT_true : ∀ i, NullHolds i → T i = S i := fun i h => by
    simp only [T, h, Set.ofPred_true, Set.univ_inter]
  have hT_false : ∀ i, ¬ NullHolds i → T i = ∅ := fun i h => by
    simp only [T, h, Set.ofPred_false, Set.empty_inter]
  have hTmeas : ∀ i, MeasurableSet (T i) := fun i => by
    by_cases h : NullHolds i
    · rw [hT_true i h]
      exact hS i h
    · rw [hT_false i h]
      exact MeasurableSet.empty
  have hTle : ∀ i, μ (T i) ≤ ENNReal.ofReal ((studies.get i).alpha : ℝ) := fun i => by
    by_cases h : NullHolds i
    · rw [hT_true i h]
      exact hle i h
    · rw [hT_false i h, measure_empty]
      exact zero_le
  have hα : ∀ i ∈ (Finset.univ : Finset (Fin studies.length)),
      (0 : ℝ) ≤ ((studies.get i).alpha : ℝ) :=
    fun i _ => by exact_mod_cast (hvalid i).alpha.1.le
  calc ∫⁻ ω, falseEventCount studies NullHolds S ω ∂μ
      = ∑ i, ∫⁻ ω, (T i).indicator (1 : Ω → ENNReal) ω ∂μ :=
        lintegral_finsetSum _ fun i _ => measurable_const.indicator (hTmeas i)
    _ = ∑ i, μ (T i) := Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hTmeas i)
    _ ≤ ∑ i, ENNReal.ofReal ((studies.get i).alpha : ℝ) := Finset.sum_le_sum fun i _ => hTle i
    _ = ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg hα).symm

/-- The number of studies charged to one account whose null holds and whose
evidence under the constant grid reaches the rejection threshold at some
prefix length, as an extended nonnegative real: `falseEventCount` at the
crossing sets of the studies. It dominates the number of false rejections
under the constant grids whatever verdicts the hosts submit, and is the
instance at the constant rules of every grid of `falseCrossingCountWith`
(`falseCrossingCount_eq_falseCrossingCountWith`). -/
def falseCrossingCount (studies : List StudySpec) (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) : Ω → ENNReal :=
  falseEventCount studies NullHolds fun i => crossingSet (studies.get i) (X i)

/-- The number of studies charged to one account whose null holds and whose
evidence under the stake rules `rules i` of the study reaches the rejection
threshold at some prefix length, as an extended nonnegative real:
`falseEventCount` at the crossing sets of the studies under their rules. It
dominates the number of false rejections under the rules whatever verdicts
the hosts submit. -/
def falseCrossingCountWith (studies : List StudySpec)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input) :
    Ω → ENNReal :=
  falseEventCount studies NullHolds fun i => crossingSetWith (studies.get i) (rules i) (X i)

/-- The dominating count under the constant grids of the studies is the
dominating count under the constant rules of every grid. -/
theorem falseCrossingCount_eq_falseCrossingCountWith (studies : List StudySpec)
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input) :
    falseCrossingCount studies NullHolds X =
      falseCrossingCountWith studies (fun i => (studies.get i).stakes.rules) NullHolds X := by
  simp only [falseCrossingCount, falseCrossingCountWith, crossingSet_eq_crossingSetWith]

/-- Under the e-factor null of every stake component of every study whose
null holds, the number of studies whose null holds and whose evidence reaches
the threshold is measurable: each crossing set is
(`measurableSet_crossingSet`). -/
theorem falseCrossingCount_measurable {μ : Measure Ω}
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i))) :
    Measurable (falseCrossingCount studies NullHolds X) :=
  falseEventCount_measurable fun i h => measurableSet_crossingSet (hnull i h)

/-- The number of false rejections, as an extended nonnegative real, is at
most the number of studies whose null holds and whose evidence reaches the
threshold, at every outcome and whatever the verdicts: rejecting requires the
evidence to reach the threshold (`rejectionSet_subset_crossingSet`). -/
theorem falseRejectionCount_le_falseCrossingCount (studies : List StudySpec)
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (V : Fin studies.length → ℕ → Ω → List Verdict) (ω : Ω) :
    ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ≤
      falseCrossingCount studies NullHolds X ω :=
  ofReal_sum_indicator_le_falseEventCount
    (R := fun i => rejectionSet (studies.get i) (X i) (V i))
    (S := fun i => crossingSet (studies.get i) (X i))
    (fun _ => rejectionSet_subset_crossingSet _ _ _) ω

/-- Under a valid specification of every study and the e-factor null of every
stake component of every study whose null holds, on a probability measure,
the integral of the number of studies whose null holds and whose evidence
reaches the threshold is at most the sum of the `alpha`: each study's crossing
set has probability at most its `alpha` (`measure_crossingSet_le`). -/
theorem lintegral_falseCrossingCount_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i))) :
    ∫⁻ ω, falseCrossingCount studies NullHolds X ω ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  lintegral_falseEventCount_le hvalid (fun i h => measurableSet_crossingSet (hnull i h))
    (fun i h => measure_crossingSet_le (hvalid i) (hnull i h))

/-- Under the e-factor null of every stake rule of every study whose null
holds, each rule's stake at a step being the rule applied to the accepted
prefix before the step, the number of studies whose null holds and whose
evidence under the rules reaches the threshold is measurable: each crossing
set under the rules is (`measurableSet_crossingSetWith`). -/
theorem falseCrossingCountWith_measurable {μ : Measure Ω}
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (studies.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i))) :
    Measurable (falseCrossingCountWith studies rules NullHolds X) :=
  falseEventCount_measurable fun i h => measurableSet_crossingSetWith (hnull i h)

/-- The number of false rejections under stake rules, as an extended
nonnegative real, is at most the number of studies whose null holds and whose
evidence under the rules reaches the threshold, at every outcome and whatever
the verdicts: rejecting requires the evidence to reach the threshold
(`rejectionSetWith_subset_crossingSetWith`). -/
theorem falseRejectionCountWith_le_falseCrossingCountWith (studies : List StudySpec)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (V : Fin studies.length → ℕ → Ω → List Verdict) (ω : Ω) :
    ENNReal.ofReal (falseRejectionCountWith studies rules NullHolds X V ω) ≤
      falseCrossingCountWith studies rules NullHolds X ω :=
  ofReal_sum_indicator_le_falseEventCount
    (R := fun i => rejectionSetWith (studies.get i) (rules i) (X i) (V i))
    (S := fun i => crossingSetWith (studies.get i) (rules i) (X i))
    (fun _ => rejectionSetWith_subset_crossingSetWith _ _ _ _) ω

/-- Under a valid specification of every study and the e-factor null of every
stake rule of every study whose null holds, on a probability measure, the
integral of the number of studies whose null holds and whose evidence under
the rules reaches the threshold is at most the sum of the `alpha`: each
study's crossing set under its rules has probability at most its `alpha`
(`measure_crossingSetWith_le`). -/
theorem lintegral_falseCrossingCountWith_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (studies.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i))) :
    ∫⁻ ω, falseCrossingCountWith studies rules NullHolds X ω ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  lintegral_falseEventCount_le hvalid (fun i h => measurableSet_crossingSetWith (hnull i h))
    (fun i h => measure_crossingSetWith_le (hvalid i) (hnull i h))

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Error budget under stake rules: across the studies charged to one
account, each valid and each rejecting on its own filtration, input process,
stake rules and verdicts over one probability space, the number of false
rejections under the rules is dominated at every outcome by a measurable
function whose integral is at most the sum of their `alpha`, so that the
lower integral of the count (`Theory.lintegral_falseRejectionCountWith_le`)
and, when the count is measurable, its Bochner integral
(`Theory.integral_falseRejectionCountWith_le`) are at most that sum. The
rules of a study are the host's stake rules for a predictable policy and
the constant rules of its grid for a constant grid, so every study charged
to the account is counted; `expected_falseRejections_le` is the instance at
the constant rules of every grid. Which nulls hold is the modeling assumption
`NullHolds`, and under it the e-factor null of every stake rule of the study
over its input process, the rule's stake at each step being the rule applied
to the accepted prefix before it, is assumed. No measurability of the
verdicts is assumed, and the count itself need not be measurable. The
dominating function is `Theory.falseCrossingCountWith`, the number of
studies whose null holds and whose evidence under the rules reaches the
threshold: each false rejection requires the study's evidence to reach its
threshold, an event of probability at most its `alpha`
(`Theory.measure_crossingSetWith_le`). -/
theorem expected_falseRejections_le_rules {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (studies.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i))) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (falseRejectionCountWith studies rules NullHolds X V ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  ⟨falseCrossingCountWith studies rules NullHolds X,
    falseCrossingCountWith_measurable studies F rules NullHolds X hnull,
    falseRejectionCountWith_le_falseCrossingCountWith studies rules NullHolds X V,
    lintegral_falseCrossingCountWith_le studies F rules NullHolds X hvalid hnull⟩

/-- Error budget: across the studies charged to one account, each valid and
each rejecting on its own filtration, input process and verdicts over one
probability space, the number of false rejections under the constant grids
is dominated at every outcome by a measurable function whose integral is at
most the sum of their `alpha`, so that the lower integral of the count
(`Theory.lintegral_falseRejectionCount_le`) and, when the count is
measurable, its Bochner integral (`Theory.integral_falseRejectionCount_le`)
are at most that sum. Which nulls hold is the modeling assumption
`NullHolds`, and under it the e-factor null of every stake component of the
study over its input process is assumed. No measurability of the verdicts is
assumed, and the count itself need not be measurable. The dominating
function is `Theory.falseCrossingCount`, the number of studies whose null
holds and whose evidence reaches the threshold: each false rejection requires
the study's evidence to reach its threshold, an event of probability at most
its `alpha` (`Theory.measure_crossingSet_le`). The count is over the
constant grid's evidence, so a study registered with a predictable policy
contributes nothing to it although it is charged to the account; the
statement covering every charged study is `expected_falseRejections_le_rules`,
of which this one is the instance at the constant rules of every grid
(`Theory.falseRejectionCount_eq_falseRejectionCountWith`). -/
theorem expected_falseRejections_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i))) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  ⟨falseCrossingCount studies NullHolds X, falseCrossingCount_measurable studies F NullHolds X hnull,
    falseRejectionCount_le_falseCrossingCount studies NullHolds X V,
    lintegral_falseCrossingCount_le studies F NullHolds X hvalid hnull⟩

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The error budget on the lower integral: under the hypotheses of
`expected_falseRejections_le`, the lower integral of the number of false
rejections is at most the sum of the `alpha`. The lower integral is defined
for every function, but it is the supremum over measurable minorants, which
for a non-measurable count can fall short of the count; the domination in
`expected_falseRejections_le` is what bounds the count from above. -/
theorem lintegral_falseRejectionCount_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i))) :
    ∫⁻ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  (lintegral_mono (falseRejectionCount_le_falseCrossingCount studies NullHolds X V)).trans
    (lintegral_falseCrossingCount_le studies F NullHolds X hvalid hnull)

/-- The error budget on the Bochner integral: under the hypotheses of
`expected_falseRejections_le`, when at every prefix length of every study
the event that every submitted verdict holds is measurable, the count of
false rejections is measurable and its expectation, the Bochner integral, is
at most the sum of the `alpha`. -/
theorem integral_falseRejectionCount_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i)))
    (hV : ∀ i n, MeasurableSet {ω | ∀ x ∈ V i n ω, x.holds = true}) :
    μ[falseRejectionCount studies NullHolds X V] ≤ ∑ i, ((studies.get i).alpha : ℝ) := by
  classical
  have hmeas : Measurable (falseRejectionCount studies NullHolds X V) := by
    unfold falseRejectionCount
    refine Finset.measurable_sum _ fun i _ => measurable_const.indicator ?_
    by_cases h : NullHolds i
    · have : {_ω | NullHolds i} ∩ rejectionSet (studies.get i) (X i) (V i) =
          rejectionSet (studies.get i) (X i) (V i) := by
        simp only [h, Set.ofPred_true, Set.univ_inter]
      rw [this]
      exact measurableSet_rejectionSet (hnull i h) (hV i)
    · have : {_ω | NullHolds i} ∩ rejectionSet (studies.get i) (X i) (V i) = ∅ := by
        simp only [h, Set.ofPred_false, Set.empty_inter]
      rw [this]
      exact MeasurableSet.empty
  have hnonneg : (0 : Ω → ℝ) ≤ᵐ[μ] falseRejectionCount studies NullHolds X V :=
    ae_of_all _ fun ω =>
      Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hα : (0 : ℝ) ≤ ∑ i, ((studies.get i).alpha : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast (hvalid i).alpha.1.le
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  calc (∫⁻ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ∂μ).toReal
      ≤ (ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (lintegral_falseRejectionCount_le studies F NullHolds X V hvalid hnull)
    _ = ∑ i, ((studies.get i).alpha : ℝ) := ENNReal.toReal_ofReal hα

/-- The error budget under stake rules on the lower integral: under the
hypotheses of `expected_falseRejections_le_rules`, the lower integral of the
number of false rejections under the rules is at most the sum of the
`alpha`; as under `lintegral_falseRejectionCount_le`, the domination is
what bounds a non-measurable count from above. -/
theorem lintegral_falseRejectionCountWith_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (studies.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i))) :
    ∫⁻ ω, ENNReal.ofReal (falseRejectionCountWith studies rules NullHolds X V ω) ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
  (lintegral_mono
    (falseRejectionCountWith_le_falseCrossingCountWith studies rules NullHolds X V)).trans
    (lintegral_falseCrossingCountWith_le studies F rules NullHolds X hvalid hnull)

/-- The error budget under stake rules on the Bochner integral: under the
hypotheses of `expected_falseRejections_le_rules`, when at every prefix
length of every study the event that every submitted verdict holds is
measurable, the count of false rejections under the rules is measurable and
its expectation, the Bochner integral, is at most the sum of the `alpha`. -/
theorem integral_falseRejectionCountWith_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (studies.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    (hV : ∀ i n, MeasurableSet {ω | ∀ x ∈ V i n ω, x.holds = true}) :
    μ[falseRejectionCountWith studies rules NullHolds X V] ≤
      ∑ i, ((studies.get i).alpha : ℝ) := by
  classical
  have hmeas : Measurable (falseRejectionCountWith studies rules NullHolds X V) := by
    unfold falseRejectionCountWith
    refine Finset.measurable_sum _ fun i _ => measurable_const.indicator ?_
    by_cases h : NullHolds i
    · have : {_ω | NullHolds i} ∩ rejectionSetWith (studies.get i) (rules i) (X i) (V i) =
          rejectionSetWith (studies.get i) (rules i) (X i) (V i) := by
        simp only [h, Set.ofPred_true, Set.univ_inter]
      rw [this]
      exact measurableSet_rejectionSetWith (hnull i h) (hV i)
    · have : {_ω | NullHolds i} ∩ rejectionSetWith (studies.get i) (rules i) (X i) (V i) = ∅ := by
        simp only [h, Set.ofPred_false, Set.empty_inter]
      rw [this]
      exact MeasurableSet.empty
  have hnonneg : (0 : Ω → ℝ) ≤ᵐ[μ] falseRejectionCountWith studies rules NullHolds X V :=
    ae_of_all _ fun ω =>
      Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hα : (0 : ℝ) ≤ ∑ i, ((studies.get i).alpha : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast (hvalid i).alpha.1.le
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  calc (∫⁻ ω, ENNReal.ofReal (falseRejectionCountWith studies rules NullHolds X V ω) ∂μ).toReal
      ≤ (ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (lintegral_falseRejectionCountWith_le studies F rules NullHolds X V hvalid hnull)
    _ = ∑ i, ((studies.get i).alpha : ℝ) := ENNReal.toReal_ofReal hα

end Savi.Theory

end
