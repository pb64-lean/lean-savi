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
  rw [Set.setOf_exists]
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
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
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

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Anytime Type I control: under a valid specification and the e-factor null
of the e-factor sequence of every stake component of the constant grid over
an input process, the decision on the evidence over the accepted prefix of
that process is `rejectNull` at some prefix length with probability at most
`alpha`, whatever verdicts the host submits at each length. The e-factor null
of every component is the modeling assumption; rejection requires the
evidence to reach `1 / alpha`, and the evidence process is a nonnegative
supermartingale starting at one, so Ville's inequality bounds the crossing.
The inputs of each design instantiate it: `anytime_typeI_le_score`,
`anytime_typeI_le_paired`, `anytime_typeI_le_assigned` and
`anytime_typeI_le_direct`; `anytime_typeI_le_rules` states it over stake
rules in place of the constant grid. -/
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
whose design is not `direct` and the score null of the paired score, the
candidate outcome's score minus the baseline outcome's, the decision on the
evidence over the accepted prefix of the paired inputs is `rejectNull` at
some prefix length with probability at most `alpha`, whatever verdicts the
host submits. A paired input has the e-factor of the scored input carrying
the same score, so the proof is that of `anytime_typeI_le_score`. -/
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
assignment, the floor on the propensities and the counterfactual null are
the modeling assumptions; every component of the constant grid is a constant
stake in `(0, 1]`, so the e-factor sequence of the assigned design at it
satisfies the e-factor null (`ipw_efactorNull`) and `anytime_typeI_le`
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
accepted prefix is `rejectNull` at some prefix length with probability at
most `alpha`, whatever verdicts the host submits. This is the statement for
a predictable policy, whose components are the host's stake rules; the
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
      ≤ ENNReal.ofReal s.alpha := by
  refine (measure_mono fun ω hω => ?_).trans (measure_mean_crossing_le hs
    (W := fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X))
    (fun rule hmem => product_supermartingale (hnull rule hmem)) (fun _ _ ω => wealth_zero _ ω)
    (fun rule hmem n ω => wealth_nonneg (hnull rule hmem).nonneg n ω))
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  have h := (s.rejectNull_implies_window n _ _ hn).2
  show s.threshold ≤ mixture rules
    (fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) n ω
  rw [← evidenceWith_prefixOf_cast, ← threshold_cast]
  exact Rat.cast_le.mpr h

/-- Anytime Type I control for a score design under stake rules: under a
valid specification whose design is not `direct`, the score null, and stake
rules whose stakes lie in `[0, 1]`, the decision on the evidence under the
rules over the accepted prefix of the scored inputs is `rejectNull` at some
prefix length with probability at most `alpha`, whatever verdicts the host
submits. The score null is the modeling assumption; each rule applied to the
accepted prefix before a step is predictable
(`Theory.measurable_comp_prefixInputs`), so its betting sequence satisfies
the e-factor null (`betFactor_efactorNull`) and `anytime_typeI_le_rules`
applies. -/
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

/-- Error budget: across the studies charged to one account, each valid and
each rejecting on its own filtration, input process and verdicts over one
probability space, the expected number of false rejections is at most the
sum of their `alpha`, the expectation being the lower integral of the count.
Which nulls hold is the modeling assumption `NullHolds`, and under it the
e-factor null of every stake component of the study over its input process
is assumed. Each false rejection requires the study's evidence to reach its
threshold, an event of probability at most its `alpha`
(`Theory.measure_crossingSet_le`), and the count is at most the sum of the
indicators of those events. The lower integral needs no measurability of the
verdicts and is never trivial; `Theory.integral_falseRejectionCount_le`
states the bound on the Bochner integral when the event that every submitted
verdict holds is measurable at each length. -/
theorem expected_falseRejections_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (studies : List StudySpec) (F : Fin studies.length → Filtration ℕ mΩ)
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (hvalid : ∀ i, (studies.get i).Valid)
    (hnull : ∀ i, NullHolds i → ∀ stake ∈ (studies.get i).stakes.components,
      EFactorNull μ (F i) (efactorSeqOf (studies.get i) (fun _ _ => stake) (X i))) :
    ∫⁻ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ∂μ
      ≤ ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) := by
  classical
  -- per study, the outcomes on which its null holds and its evidence reaches the threshold
  let S : Fin studies.length → Set Ω := fun i =>
    {_ω | NullHolds i} ∩ crossingSet (studies.get i) (X i)
  have hS_true : ∀ i, NullHolds i → S i = crossingSet (studies.get i) (X i) := fun i h => by
    simp only [S, h, Set.setOf_true, Set.univ_inter]
  have hS_false : ∀ i, ¬ NullHolds i → S i = ∅ := fun i h => by
    simp only [S, h, Set.setOf_false, Set.empty_inter]
  have hSmeas : ∀ i, MeasurableSet (S i) := fun i => by
    by_cases h : NullHolds i
    · rw [hS_true i h]
      exact measurableSet_crossingSet (hnull i h)
    · rw [hS_false i h]
      exact MeasurableSet.empty
  have hSle : ∀ i, μ (S i) ≤ ENNReal.ofReal ((studies.get i).alpha : ℝ) := fun i => by
    by_cases h : NullHolds i
    · rw [hS_true i h]
      exact measure_crossingSet_le (hvalid i) (hnull i h)
    · rw [hS_false i h, measure_empty]
      exact zero_le
  have hα : ∀ i ∈ (Finset.univ : Finset (Fin studies.length)),
      (0 : ℝ) ≤ ((studies.get i).alpha : ℝ) :=
    fun i _ => by exact_mod_cast (hvalid i).alpha.1.le
  -- the count is dominated by the sum of the indicators of those events
  have hdom : ∀ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ≤
      ∑ i, (S i).indicator (1 : Ω → ENNReal) ω := fun ω => by
    have hreal : falseRejectionCount studies NullHolds X V ω ≤
        ∑ i, (S i).indicator (1 : Ω → ℝ) ω := by
      unfold falseRejectionCount
      refine Finset.sum_le_sum fun i _ => ?_
      exact Set.indicator_le_indicator_of_subset
        (Set.inter_subset_inter_right _ (rejectionSet_subset_crossingSet _ _ _))
        (fun _ => zero_le_one) ω
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun i => (S i).indicator (1 : Ω → ℝ) ω)
      fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ω ∈ S i <;> simp [Set.indicator, h]
  calc ∫⁻ ω, ENNReal.ofReal (falseRejectionCount studies NullHolds X V ω) ∂μ
      ≤ ∫⁻ ω, ∑ i, (S i).indicator (1 : Ω → ENNReal) ω ∂μ := lintegral_mono hdom
    _ = ∑ i, ∫⁻ ω, (S i).indicator (1 : Ω → ENNReal) ω ∂μ :=
        lintegral_finsetSum _ fun i _ => measurable_const.indicator (hSmeas i)
    _ = ∑ i, μ (S i) := Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hSmeas i)
    _ ≤ ∑ i, ENNReal.ofReal ((studies.get i).alpha : ℝ) := Finset.sum_le_sum fun i _ => hSle i
    _ = ENNReal.ofReal (∑ i, ((studies.get i).alpha : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg hα).symm

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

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
        simp only [h, Set.setOf_true, Set.univ_inter]
      rw [this]
      exact measurableSet_rejectionSet (hnull i h) (hV i)
    · have : {_ω | NullHolds i} ∩ rejectionSet (studies.get i) (X i) (V i) = ∅ := by
        simp only [h, Set.setOf_false, Set.empty_inter]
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
          (expected_falseRejections_le studies F NullHolds X V hvalid hnull)
    _ = ∑ i, ((studies.get i).alpha : ℝ) := ENNReal.toReal_ofReal hα

end Savi.Theory

end
