import Savi.Theory.Basic
import Savi.Theory.Drift
import Savi.Theory.Anytime

/-!
# The expected first crossing index

Under conditional drift above the margin, the log-wealth of one stake
component less the growth rate per admission is a submartingale with bounded
increments. Optional stopping at the first time the component's wealth
reaches the number of components over `alpha`, truncated at `maxAdmitted`,
bounds the expected first crossing index of the evidence by the Wald-type
expression `waldBound`: the evidence is the mean of the component wealths, so
it reaches `1 / alpha` no later than the component reaches the number of
components over `alpha`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The log-wealth of a component with the e-factor sequence `E` after `n`
admissions. -/
def logWealth (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := Real.log (wealth E n ω)

/-! ### The wealth at a constant stake -/

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, the wealth
of the component is positive. -/
theorem wealth_efactorSeq_pos {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    0 < wealth (efactorSeq s (fun _ _ => stake) D) n ω :=
  Finset.prod_pos fun i _ => efactorSeq_pos h hstake D (i + 1) ω

/-- The wealth of the component at a constant stake after `n` admissions is
measurable at time `n` when the score of every unit is measurable at the
unit's admission. -/
theorem wealth_efactorSeq_adapted {F : Filtration ℕ mΩ} (s : StudySpec) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) (stake : ℚ) :
    Adapted F (wealth (efactorSeq s (fun _ _ => stake) D)) := fun n =>
  (wealth_stronglyMeasurable (fun n =>
    efactorSeq_stronglyMeasurable s (Λ := fun _ _ => stake) (n := n) measurable_const (hD n))
    n).measurable

/-- The evidence process of a score design under the constant grid is
adapted when the score of every unit is measurable at the unit's admission:
it is the mean of the adapted component wealths. -/
theorem evidenceProcess_adapted {F : Filtration ℕ mΩ} (s : StudySpec) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) : Adapted F (evidenceProcess s D) := fun n =>
  mixture_measurable fun stake _ => wealth_efactorSeq_adapted s hD stake n

/-- The first crossing index is a stopping time of the filtration when the
score of every unit is measurable at the unit's admission: it is the first
time, at most `maxAdmitted`, at which the adapted evidence process reaches
the threshold. -/
theorem crossingIndex_isStoppingTime {F : Filtration ℕ mΩ} (s : StudySpec) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) :
    IsStoppingTime F fun ω => ((crossingIndex s D ω : ℕ) : ℕ∞) :=
  (evidenceProcess_adapted s hD).isStoppingTime_hittingBtwn measurableSet_Ici

/-- The first crossing index is measurable when the score of every unit is
measurable at the unit's admission, so that its expectation in
`crossingIndex_expectation_le` is the integral of a measurable, bounded
function: each of its level sets is measurable, as it is a stopping time. -/
theorem crossingIndex_measurable {F : Filtration ℕ mΩ} (s : StudySpec) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) : Measurable (crossingIndex s D) := by
  refine measurable_to_countable' fun k => ?_
  have h := (crossingIndex_isStoppingTime s hD).measurableSet_eq k
  have hset : crossingIndex s D ⁻¹' {k} =
      {ω | ((crossingIndex s D ω : ℕ) : ℕ∞) = (k : ℕ∞)} := by
    ext ω
    simp
  rw [hset]
  exact F.le _ _ h

/-! ### The log-wealth -/

/-- The log-wealth after no admissions is zero. -/
theorem logWealth_zero (E : ℕ → Ω → ℝ) (ω : Ω) : logWealth E 0 ω = 0 := by
  simp [logWealth, wealth_zero]

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, admitting
one more unit adds the log of the unit's e-factor to the log-wealth. -/
theorem logWealth_succ {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    logWealth (efactorSeq s (fun _ _ => stake) D) (n + 1) ω =
      logWealth (efactorSeq s (fun _ _ => stake) D) n ω +
        Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) := by
  unfold logWealth
  rw [wealth_succ, Real.log_mul (wealth_efactorSeq_pos h hstake D n ω).ne'
    (efactorSeq_pos h hstake D (n + 1) ω).ne']

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, the log of
every e-factor of the betting sequence has magnitude at most the sum of the
magnitudes of `log (1 - stake)` and `log (1 + stake)`. -/
theorem abs_log_efactorSeq_le {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {stake : ℚ} (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    |Real.log (efactorSeq s (fun _ _ => stake) D n ω)| ≤
      |Real.log (1 - (stake : ℝ))| + |Real.log (1 + (stake : ℝ))| := by
  rw [abs_le]
  have h1 := log_one_sub_le_log_efactorSeq h hstake D n ω
  have h2 := log_efactorSeq_le h hstake D n ω
  constructor
  · linarith [neg_abs_le (Real.log (1 - (stake : ℝ))), abs_nonneg (Real.log (1 + (stake : ℝ)))]
  · linarith [le_abs_self (Real.log (1 + (stake : ℝ))), abs_nonneg (Real.log (1 - (stake : ℝ)))]

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, the
log-wealth after `n` admissions has magnitude at most `n` times the bound on
the magnitude of one log e-factor. -/
theorem abs_logWealth_le {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    |logWealth (efactorSeq s (fun _ _ => stake) D) n ω| ≤
      n * (|Real.log (1 - (stake : ℝ))| + |Real.log (1 + (stake : ℝ))|) := by
  induction n with
  | zero => simp [logWealth_zero]
  | succ n ih =>
    rw [logWealth_succ h hstake D n ω]
    have h1 := abs_log_efactorSeq_le h hstake D (n + 1) ω
    have h2 := abs_add_le (logWealth (efactorSeq s (fun _ _ => stake) D) n ω)
      (Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω))
    push_cast
    linarith

/-- The log-wealth of the component at a constant stake after `n` admissions
is measurable at time `n` when the score of every unit is measurable at the
unit's admission. -/
theorem logWealth_stronglyMeasurable {F : Filtration ℕ mΩ} (s : StudySpec) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) (stake : ℚ) (n : ℕ) :
    StronglyMeasurable[F n] (logWealth (efactorSeq s (fun _ _ => stake) D) n) :=
  (Real.measurable_log.comp (wealth_efactorSeq_adapted s hD stake n)).stronglyMeasurable

/-- Under `0 ≤ margin < bound`, a constant stake in `[0, 1)` and scores
measurable at admission, the log e-factor of unit `n + 1` is integrable on a
finite measure. -/
theorem log_efactorSeq_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) (n : ℕ) :
    Integrable (fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω)) μ := by
  have hEm : Measurable (efactorSeq s (fun _ _ => stake) D (n + 1)) :=
    ((efactorSeq_stronglyMeasurable s (Λ := fun _ _ => stake) (n := n) measurable_const
      (hD n)).mono (F.le _)).measurable
  refine Integrable.of_bound (Real.measurable_log.comp hEm).aestronglyMeasurable
    (|Real.log (1 - (stake : ℝ))| + |Real.log (1 + (stake : ℝ))|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_efactorSeq_le h hstake D (n + 1) ω

/-- Under `0 ≤ margin < bound`, a constant stake in `[0, 1)` and scores
measurable at admission, the log-wealth after `n` admissions is integrable on
a finite measure. -/
theorem logWealth_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) (n : ℕ) :
    Integrable (logWealth (efactorSeq s (fun _ _ => stake) D) n) μ := by
  refine Integrable.of_bound
    ((logWealth_stronglyMeasurable s hD stake n).mono (F.le n)).aestronglyMeasurable
    (n * (|Real.log (1 - (stake : ℝ))| + |Real.log (1 + (stake : ℝ))|))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_logWealth_le h hstake D n ω

/-! ### The log-wealth less the growth rate as a submartingale -/

/-- Under `0 ≤ margin < bound`, scores measurable at admission, conditional
drift `δ` (a modeling assumption) and a constant stake in `[0, 1/2]`, the
log-wealth of the component less `n` times the growth rate is a
submartingale on a finite measure: each increment is the log e-factor of the
admitted unit less the growth rate, whose conditional mean given the past is
nonnegative (`growthRate_le_condExp_log`). -/
theorem logWealth_sub_growth_submartingale {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {D : ℕ → Ω → ℚ} (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1)))
    {δ : ℝ} (hdrift : ∀ n, (fun _ => δ) ≤ᵐ[μ]
      μ[fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) | F n])
    {stake : ℚ} (hstake : 0 ≤ stake ∧ stake ≤ 1 / 2) :
    Submartingale (fun n ω => logWealth (efactorSeq s (fun _ _ => stake) D) n ω -
      (n : ℝ) * growthRate s δ stake) F μ := by
  have hstake1 : 0 ≤ stake ∧ stake < 1 := ⟨hstake.1, by linarith [hstake.2]⟩
  have hadp : StronglyAdapted F fun n ω =>
      logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake :=
    fun n => (logWealth_stronglyMeasurable s hD stake n).sub stronglyMeasurable_const
  have hint : ∀ n, Integrable (fun ω =>
      logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake) μ :=
    fun n => (logWealth_integrable h hstake1 hD n).sub (integrable_const _)
  refine submartingale_nat hadp hint fun n => ?_
  show (fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake)
    ≤ᵐ[μ] μ[fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) (n + 1) ω -
      ((n + 1 : ℕ) : ℝ) * growthRate s δ stake | F n]
  -- the process after `n + 1` admissions is the process after `n` plus one increment
  have hsplit : (fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) (n + 1) ω -
      ((n + 1 : ℕ) : ℝ) * growthRate s δ stake) =
      (fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake)
        + fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) -
          growthRate s δ stake := by
    funext ω
    rw [Pi.add_apply, logWealth_succ h hstake1 D n ω]
    push_cast
    ring
  have hLi : Integrable (fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) -
      growthRate s δ stake) μ :=
    (log_efactorSeq_integrable h hstake1 hD n).sub (integrable_const _)
  have h1 := condExp_add (hint n) hLi (F n)
  have h2 : μ[fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) n ω -
      (n : ℝ) * growthRate s δ stake | F n] =
      fun ω => logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake :=
    condExp_of_stronglyMeasurable (F.le n) (hadp n) (hint n)
  have h3 : μ[fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) -
      growthRate s δ stake | F n] =ᵐ[μ]
      μ[fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) | F n] -
        μ[fun _ => growthRate s δ stake | F n] :=
    condExp_sub (log_efactorSeq_integrable (μ := μ) h hstake1 hD n)
      (integrable_const (growthRate s δ stake)) (F n)
  have h4 : μ[fun _ => growthRate s δ stake | F n] = fun _ => growthRate s δ stake :=
    condExp_const (F.le n) (growthRate s δ stake)
  have h5 := growthRate_le_condExp_log h hD hdrift hstake n
  rw [hsplit]
  filter_upwards [h1, h3, h5] with ω h1ω h3ω h5ω
  rw [h1ω, Pi.add_apply, h2, h3ω, Pi.sub_apply, h4]
  beta_reduce
  linarith

/-! ### The component's wealth against the evidence -/

/-- Under `0 ≤ margin < bound` and a positive `alpha`, when the wealth of a
component of the grid after `n` admissions is at least the number of
components over `alpha`, the evidence process after `n` admissions is at
least the rejection threshold: the evidence is the mean of the nonnegative
component wealths. -/
theorem threshold_le_evidenceProcess {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    (hα : 0 < s.alpha) {D : ℕ → Ω → ℚ} {stake : ℚ} (hstake : stake ∈ s.stakes.components)
    (n : ℕ) (ω : Ω)
    (hW : (s.stakes.components.length : ℝ) / s.alpha ≤
      wealth (efactorSeq s (fun _ _ => stake) D) n ω) :
    s.threshold ≤ evidenceProcess s D n ω := by
  have hK : (0 : ℝ) < s.stakes.components.length := by
    exact_mod_cast List.length_pos_of_mem hstake
  have hα' : (0 : ℝ) < s.alpha := by exact_mod_cast hα
  have hle : wealth (efactorSeq s (fun _ _ => stake) D) n ω ≤
      (s.stakes.components.map fun st => wealth (efactorSeq s (fun _ _ => st) D) n ω).sum := by
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.mpr ⟨stake, hstake, rfl⟩)
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
    have hst' := StakePolicy.mem_components hst
    exact wealth_nonneg (fun i ω => efactorSeq_nonneg h (Λ := fun _ _ => st)
      (fun _ _ => ⟨hst'.1.le, hst'.2⟩) D (i + 1) ω) n ω
  simp only [evidenceProcess, mixture, StudySpec.threshold]
  rw [le_div_iff₀ hK]
  calc 1 / (s.alpha : ℝ) * s.stakes.components.length
      = (s.stakes.components.length : ℝ) / s.alpha := by ring
    _ ≤ wealth (efactorSeq s (fun _ _ => stake) D) n ω := hW
    _ ≤ _ := hle

/-- Under `0 ≤ margin < bound` and a positive `alpha`, the first crossing
index is at most the first time, at most `maxAdmitted`, at which the wealth
of a component of the grid reaches the number of components over `alpha`. -/
theorem crossingIndex_le_hittingBtwn {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    (hα : 0 < s.alpha) {D : ℕ → Ω → ℚ} {stake : ℚ} (hstake : stake ∈ s.stakes.components)
    (ω : Ω) :
    crossingIndex s D ω ≤
      hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D))
        (Set.Ici ((s.stakes.components.length : ℝ) / s.alpha)) 0 s.maxAdmitted ω := by
  by_cases hex : ∃ j ∈ Set.Icc 0 s.maxAdmitted, wealth (efactorSeq s (fun _ _ => stake) D) j ω ∈
    Set.Ici ((s.stakes.components.length : ℝ) / s.alpha)
  · -- at the component's crossing the evidence is at least the threshold
    have hmem := hittingBtwn_mem_set hex
    rw [Set.mem_Ici] at hmem
    exact hittingBtwn_le_of_mem (Nat.zero_le _) (hittingBtwn_le ω)
      (Set.mem_Ici.mpr (threshold_le_evidenceProcess h hα hstake _ ω hmem))
  · -- the component never crosses, so its hitting time is `maxAdmitted`
    have hend : hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D))
        (Set.Ici ((s.stakes.components.length : ℝ) / s.alpha)) 0 s.maxAdmitted ω =
        s.maxAdmitted := by
      simp only [hittingBtwn, ite_eq_right hex]
    rw [hend]
    exact crossingIndex_le s D ω

/-- Under `0 ≤ margin < bound`, a constant stake in `[0, 1)` and a level
`L ≥ 1`, the log-wealth at the first time, at most `N`, at which the wealth
reaches `L` is at most `log L + log (1 + stake)`: the wealth one admission
earlier is below `L`, and one e-factor is at most `1 + stake`. -/
theorem logWealth_hittingBtwn_le {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {stake : ℚ} (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) {L : ℝ} (hL : 1 ≤ L) (N : ℕ)
    (ω : Ω) :
    logWealth (efactorSeq s (fun _ _ => stake) D)
        (hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D)) (Set.Ici L) 0 N ω) ω ≤
      Real.log L + Real.log (1 + stake) := by
  have hs0 : (0 : ℝ) ≤ stake := by exact_mod_cast hstake.1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog1 : 0 ≤ Real.log (1 + (stake : ℝ)) := Real.log_nonneg (by linarith)
  cases hj : hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D)) (Set.Ici L) 0 N ω with
  | zero =>
    rw [logWealth_zero]
    linarith
  | succ j =>
    have hlt : j < hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D)) (Set.Ici L) 0 N ω := by
      rw [hj]
      exact Nat.lt_succ_self j
    have hnot := notMem_of_lt_hittingBtwn hlt (Nat.zero_le j)
    simp only [Set.mem_Ici, not_le] at hnot
    have hWpos := wealth_efactorSeq_pos h hstake D j ω
    have h1 : Real.log (wealth (efactorSeq s (fun _ _ => stake) D) j ω) ≤ Real.log L :=
      Real.log_le_log hWpos hnot.le
    have h2 := log_efactorSeq_le h hstake D (j + 1) ω
    rw [logWealth_succ h hstake D j ω]
    unfold logWealth
    linarith

end Savi.Theory

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under a valid scored or paired specification, scores measurable at
admission, conditional drift `δ` above the margin (the
conditional mean given the past of the clipped score of every unit is at
least `δ`), and a component `stake` of the grid at most `1/2` with positive
growth rate, the expected first crossing index, truncated at `maxAdmitted`,
is at most the Wald-type bound through that component: the log of the number
of components over `alpha`, plus the log of `1 + stake`, over the growth
rate. In the paired design the score is the difference of the two clipped
arm scores. The measurability of the scores at admission and the conditional drift
are modeling assumptions on the probability model. The expectation is a
genuine one: the first crossing index is measurable
(`Theory.crossingIndex_measurable`) and bounded by `maxAdmitted`. The
log-wealth of the component less the growth rate per admission is a
submartingale; optional stopping at the first time, at most `maxAdmitted`,
at which the component's wealth reaches the number of components over
`alpha` bounds the expected stopping time, and the evidence reaches
`1 / alpha` no later than that. -/
theorem crossingIndex_expectation_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid)
    (hdesign : s.design = .scored ∨ s.design = .paired)
    {D : ℕ → Ω → ℚ} (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1)))
    {δ : ℝ} (hdrift : ∀ n, (fun _ => δ) ≤ᵐ[μ]
      μ[fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) | F n])
    {stake : ℚ} (hstake : stake ∈ s.stakes.components) (hhalf : stake ≤ 1 / 2)
    (hgrowth : 0 < growthRate s δ stake) :
    μ[fun ω => (crossingIndex s D ω : ℝ)] ≤ waldBound s δ stake := by
  have h : 0 ≤ s.margin ∧ s.margin < s.bound := by
    rcases hs.bound with h | h
    · simp [h] at hdesign
    · exact ⟨h.2.1, h.2.2⟩
  have hpos := StakePolicy.mem_components hstake
  have hstake' : 0 ≤ stake ∧ stake ≤ 1 / 2 := ⟨hpos.1.le, hhalf⟩
  have hstake1 : 0 ≤ stake ∧ stake < 1 := ⟨hpos.1.le, by linarith⟩
  have hα : (0 : ℝ) < s.alpha := by exact_mod_cast hs.alpha.1
  have hα1 : (s.alpha : ℝ) < 1 := by exact_mod_cast hs.alpha.2
  have hK1 : (1 : ℝ) ≤ s.stakes.components.length := by
    exact_mod_cast Nat.succ_le_of_lt (List.length_pos_of_mem hstake)
  have hL1 : (1 : ℝ) ≤ (s.stakes.components.length : ℝ) / s.alpha := by
    rw [le_div_iff₀ hα]
    linarith
  -- the first time, at most `maxAdmitted`, at which the component's wealth reaches the
  -- number of components over `alpha`
  obtain ⟨τ', hτ'⟩ : ∃ τ' : Ω → ℕ, τ' = hittingBtwn (wealth (efactorSeq s (fun _ _ => stake) D))
      (Set.Ici ((s.stakes.components.length : ℝ) / s.alpha)) 0 s.maxAdmitted := ⟨_, rfl⟩
  have hτ : IsStoppingTime F fun ω => ((τ' ω : ℕ) : ℕ∞) := by
    rw [hτ']
    exact (Theory.wealth_efactorSeq_adapted s hD stake).isStoppingTime_hittingBtwn measurableSet_Ici
  have hτle : ∀ ω, τ' ω ≤ s.maxAdmitted := fun ω => by
    rw [hτ']
    exact hittingBtwn_le ω
  have hbdd : ∀ ω, ((τ' ω : ℕ) : ℕ∞) ≤ (s.maxAdmitted : ℕ∞) := fun ω =>
    ENat.natCast_le_natCast.mpr (hτle ω)
  have hcross : ∀ ω, crossingIndex s D ω ≤ τ' ω := fun ω => by
    rw [hτ']
    exact Theory.crossingIndex_le_hittingBtwn h hs.alpha.1 hstake ω
  have hlogW : ∀ ω, Theory.logWealth (efactorSeq s (fun _ _ => stake) D) (τ' ω) ω ≤
      Real.log ((s.stakes.components.length : ℝ) / s.alpha) + Real.log (1 + stake) := fun ω => by
    rw [hτ']
    exact Theory.logWealth_hittingBtwn_le h hstake1 D hL1 s.maxAdmitted ω
  -- the submartingale and its stopped value
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ, Y = fun n ω =>
      Theory.logWealth (efactorSeq s (fun _ _ => stake) D) n ω - (n : ℝ) * growthRate s δ stake :=
    ⟨_, rfl⟩
  have hsub : Submartingale Y F μ := by
    rw [hY]
    exact Theory.logWealth_sub_growth_submartingale h hD hdrift hstake'
  have hsv : ∀ ω, stoppedValue Y (fun ω => ((τ' ω : ℕ) : ℕ∞)) ω =
      Theory.logWealth (efactorSeq s (fun _ _ => stake) D) (τ' ω) ω -
        (τ' ω : ℝ) * growthRate s δ stake := fun ω => by
    rw [hY]
    rfl
  -- optional stopping: the stopped value has nonnegative mean
  have hstop : 0 ≤ μ[stoppedValue Y fun ω => ((τ' ω : ℕ) : ℕ∞)] := by
    have h0 := hsub.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
      (fun ω => by
        show ((0 : ℕ) : ℕ∞) ≤ ((τ' ω : ℕ) : ℕ∞)
        exact ENat.natCast_le_natCast.mpr (Nat.zero_le _))
      hbdd
    rw [stoppedValue_const] at h0
    have hY0 : Y 0 = fun _ => (0 : ℝ) := by
      funext ω
      rw [hY]
      simp [Theory.logWealth_zero]
    rw [hY0] at h0
    simpa using h0
  -- the stopping time is integrable
  have hτint : Integrable (fun ω => (τ' ω : ℝ)) μ :=
    integrable_stoppedValue ℕ hτ (u := fun n (_ : Ω) => (n : ℝ)) (fun n => integrable_const _) hbdd
  -- the growth rate times the expected stopping time is at most the bound on the stopped
  -- log-wealth
  have hgτ : growthRate s δ stake * μ[fun ω => (τ' ω : ℝ)] ≤
      Real.log ((s.stakes.components.length : ℝ) / s.alpha) + Real.log (1 + stake) := by
    have hle : μ[stoppedValue Y fun ω => ((τ' ω : ℕ) : ℕ∞)] ≤
        μ[fun ω => (Real.log ((s.stakes.components.length : ℝ) / s.alpha) +
          Real.log (1 + stake)) - (τ' ω : ℝ) * growthRate s δ stake] :=
      integral_mono (integrable_stoppedValue ℕ hτ hsub.integrable hbdd)
        ((integrable_const _).sub (hτint.mul_const _)) fun ω => by
          rw [hsv ω]
          linarith [hlogW ω]
    rw [integral_sub (integrable_const _) (hτint.mul_const _), integral_const,
      integral_mul_const] at hle
    simp only [probReal_univ, one_smul] at hle
    linarith
  -- the crossing index is at most the stopping time
  have hint_cross : μ[fun ω => (crossingIndex s D ω : ℝ)] ≤ μ[fun ω => (τ' ω : ℝ)] :=
    integral_mono_of_nonneg (ae_of_all _ fun ω => Nat.cast_nonneg _) hτint
      (ae_of_all _ fun ω => Nat.cast_le.mpr (hcross ω))
  unfold waldBound
  rw [le_div_iff₀ hgrowth]
  calc μ[fun ω => (crossingIndex s D ω : ℝ)] * growthRate s δ stake
      ≤ μ[fun ω => (τ' ω : ℝ)] * growthRate s δ stake :=
        mul_le_mul_of_nonneg_right hint_cross hgrowth.le
    _ = growthRate s δ stake * μ[fun ω => (τ' ω : ℝ)] := mul_comm _ _
    _ ≤ _ := hgτ

end Savi

end
