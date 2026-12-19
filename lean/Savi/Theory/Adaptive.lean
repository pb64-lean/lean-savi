import Savi.Theory.Ville

/-! # Adaptive registration and error budgets -/

open MeasureTheory

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem crossing_one_le {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X F μ) (hnn : ∀ n ω, 0 ≤ X n ω)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    μ.restrict A {ω | ∃ n, 1 ≤ X n ω} ≤ ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ := by
  let S (N : ℕ) := {ω | ∃ n ≤ N, 1 ≤ X n ω}
  have hmono : Monotone S := fun _ _ h _ ⟨n, hn, hx⟩ => ⟨n, hn.trans h, hx⟩
  have hu : {ω | ∃ n, 1 ≤ X n ω} = ⋃ N, S N := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩
  rw [hu, hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  let τ : Ω → ℕ∞ := fun ω => (hittingBtwn X (Set.Ici 1) 0 N ω : ℕ)
  have hτ : IsStoppingTime F τ :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hstop : Supermartingale (stoppedProcess X τ) F μ := by
    simpa only [show stoppedProcess (-X) τ = -stoppedProcess X τ from rfl, neg_neg] using
      (hX.neg.stoppedProcess hτ).neg
  have hsub : S N ⊆ {ω | 1 ≤ stoppedProcess X τ N ω} := by
    intro ω ⟨n, hn, hx⟩
    have hb : τ ω ≤ (N : ℕ∞) := ENat.natCast_le_natCast.mpr (hittingBtwn_le ω)
    rw [Set.mem_ofPred_eq, stoppedProcess_eq_of_ge hb]
    exact stoppedValue_hittingBtwn_mem ⟨n, ⟨Nat.zero_le n, hn⟩, hx⟩
  have hle := hstop.setIntegral_le (Nat.zero_le N) hA
  have hz : stoppedProcess X τ 0 = X 0 :=
    funext fun ω => stoppedProcess_eq_of_le (ENat.natCast_le_natCast.mpr (Nat.zero_le
      (hittingBtwn X (Set.Ici 1) 0 N ω)))
  rw [hz] at hle
  have hpos : 0 ≤ᵐ[μ.restrict A] stoppedProcess X τ N :=
    ae_of_all _ fun ω => show 0 ≤ X _ ω from hnn _ ω
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hpos (hstop.integrable N).integrableOn 1
  rw [one_mul] at hmarkov
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable 0).integrableOn
    (ae_of_all _ (hnn 0))]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hmarkov.trans hle))

omit [IsProbabilityMeasure μ] in
private theorem mul_initial_supermartingale {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M F μ) {w : Ω → ℝ} (hw : Measurable[F 0] w)
    (hb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) : Supermartingale (fun n => w * M n) F μ := by
  have hm : ∀ n, StronglyMeasurable[F n] w :=
    fun n => hw.stronglyMeasurable.mono (F.mono (Nat.zero_le n))
  have hi : ∀ n, Integrable (w * M n) μ := fun n =>
    (hM.integrable n).bdd_mul ((hm n).mono (F.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  refine ⟨fun n => (hm n).mul (hM.stronglyMeasurable n), fun i j hij => ?_, hi⟩
  exact (condExp_mul_of_stronglyMeasurable_left (hm i) (hi j) (hM.integrable j)).trans_le
    ((hM.condExp_ae_le hij).mono fun ω h => mul_le_mul_of_nonneg_left h (hb ω).1)

/-- Ville's inequality on each registration event at a registration-measurable level. -/
theorem ville_cond {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Supermartingale M F μ)
    (h0 : ∀ ω, M 0 ω = 1) (hnn : ∀ n ω, 0 ≤ M n ω)
    {H : MeasurableSpace Ω} (hH : H ≤ F 0) {A : Set Ω} (hA : MeasurableSet[H] A)
    {α : Ω → ℝ} (hα : Measurable[H] α) (hpos : ∀ ω, 0 < α ω) :
    ∫⁻ ω in A, {ω | ∃ n, 1 / α ω ≤ M n ω}.indicator (1 : Ω → ENNReal) ω ∂μ ≤
      ∫⁻ ω in A, ENNReal.ofReal (α ω) ∂μ := by
  let w := fun ω => min (α ω) 1
  have hw : Measurable[F 0] w := (hα.mono hH le_rfl).min measurable_const
  have hb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 :=
    fun ω => ⟨le_min (hpos ω).le zero_le_one, min_le_right _ _⟩
  refine (lintegral_indicator_one_le _).trans ((measure_mono ?_).trans
    ((crossing_one_le (mul_initial_supermartingale hM hw hb)
      (fun n ω => mul_nonneg (hb ω).1 (hnn n ω)) (hH _ hA)).trans ?_))
  · intro ω hω
    obtain ⟨n, hn⟩ := hω
    rcases le_total (α ω) 1 with h | h
    · exact ⟨n, by rw [Pi.mul_apply, show w ω = α ω from min_eq_left h, mul_comm]
                   exact (div_le_iff₀ (hpos ω)).mp hn⟩
    · exact ⟨0, by rw [Pi.mul_apply, show w ω = 1 from min_eq_right h, h0, one_mul]⟩
  · refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    rw [Pi.mul_apply, h0, mul_one]
    exact min_le_left _ _

/-- Conditional validity at registration bounds the integral on the true-null event. -/
theorem falseRejection_le_of_condExp {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {T R : Set Ω} (hT : MeasurableSet[H] T) (hR : MeasurableSet[mΩ] R) {α : Ω → ℝ}
    (h : T.indicator (μ[R.indicator (1 : Ω → ℝ) | H]) ≤ᵐ[μ] T.indicator α) :
    ∫⁻ ω in T, R.indicator (1 : Ω → ENNReal) ω ∂μ ≤ ∫⁻ ω in T, ENNReal.ofReal (α ω) ∂μ := by
  have hi : Integrable (R.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hR
  have hn : (0 : Ω → ℝ) ≤ᵐ[μ] R.indicator 1 :=
    ae_of_all _ fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [lintegral_indicator_one hR, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← measureReal_def, ← integral_indicator_one hR, ← setIntegral_condExp hH hi hT,
    ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg hn))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (hH _ hT), ae_restrict_of_ae h] with ω hω hle
  rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω] at hle
  exact ENNReal.ofReal_le_ofReal hle

variable {ι : Type*} [Countable ι] {T R : ι → Set Ω} {α : ι → Ω → ℝ} {B : ℝ}

/-- A pathwise budget bounds expected false rejections under per-registration integral bounds. -/
theorem expected_falseRejections_le_adaptive_of_setLIntegral
    (hT : ∀ j, MeasurableSet (T j)) (hR : ∀ j, MeasurableSet (R j))
    (hα : ∀ j, Measurable (α j))
    (hvalid : ∀ j, ∫⁻ ω in T j, (R j).indicator (1 : Ω → ENNReal) ω ∂μ ≤
      ∫⁻ ω in T j, ENNReal.ofReal (α j ω) ∂μ)
    (hbudget : ∀ ω, ∑' j, ENNReal.ofReal (α j ω) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ∑' j, (T j ∩ R j).indicator (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal B := by
  rw [lintegral_tsum (f := fun j => (T j ∩ R j).indicator (1 : Ω → ENNReal))
    fun j => (measurable_const.indicator ((hT j).inter (hR j))).aemeasurable]
  calc
    _ ≤ ∑' j, ∫⁻ ω, ENNReal.ofReal (α j ω) ∂μ := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [lintegral_indicator_one ((hT j).inter (hR j)), Set.inter_comm,
        ← Measure.restrict_apply (μ := μ) (hR j), ← lintegral_indicator_one (hR j)]
      exact (hvalid j).trans (setLIntegral_le_lintegral _ _)
    _ = ∫⁻ ω, ∑' j, ENNReal.ofReal (α j ω) ∂μ :=
      (lintegral_tsum fun j => (hα j).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono hbudget
    _ = _ := by simp

variable {H : ι → MeasurableSpace Ω}

/-- Conditional validity at registration and a pathwise budget control expected false rejections. -/
theorem expected_falseRejections_le_adaptive (hH : ∀ j, H j ≤ mΩ)
    (hα : ∀ j, Measurable[H j] (α j)) (hT : ∀ j, MeasurableSet[H j] (T j))
    (hR : ∀ j, MeasurableSet (R j))
    (hvalid : ∀ j, (T j).indicator (μ[(R j).indicator (1 : Ω → ℝ) | H j]) ≤ᵐ[μ]
      (T j).indicator (α j))
    (hbudget : ∀ ω, ∑' j, ENNReal.ofReal (α j ω) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ∑' j, (T j ∩ R j).indicator (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal B :=
  expected_falseRejections_le_adaptive_of_setLIntegral (fun j => hH j _ (hT j)) hR
    (fun j => (hα j).mono (hH j) le_rfl)
    (fun j => falseRejection_le_of_condExp (hH j) (hT j) (hR j) (hvalid j)) hbudget

/-- The probability of any false rejection is at most the adaptive budget. -/
theorem familywise_error_le_adaptive (hH : ∀ j, H j ≤ mΩ)
    (hα : ∀ j, Measurable[H j] (α j)) (hT : ∀ j, MeasurableSet[H j] (T j))
    (hR : ∀ j, MeasurableSet (R j))
    (hvalid : ∀ j, (T j).indicator (μ[(R j).indicator (1 : Ω → ℝ) | H j]) ≤ᵐ[μ]
      (T j).indicator (α j))
    (hbudget : ∀ ω, ∑' j, ENNReal.ofReal (α j ω) ≤ ENNReal.ofReal B) :
    μ (⋃ j, T j ∩ R j) ≤ ENNReal.ofReal B := by
  have h := expected_falseRejections_le_adaptive hH hα hT hR hvalid hbudget
  have hm : ∀ j, MeasurableSet (T j ∩ R j) := fun j => (hH j _ (hT j)).inter (hR j)
  rw [lintegral_tsum (f := fun j => (T j ∩ R j).indicator (1 : Ω → ENNReal))
    fun j => (measurable_const.indicator (hm j)).aemeasurable] at h
  simp_rw [lintegral_indicator_one (hm _)] at h
  exact (measure_iUnion_le _).trans h

private theorem finite_budget {n : ℕ} {α : Fin n → Ω → ℝ} (hnn : ∀ j ω, 0 ≤ α j ω)
    (hbudget : ∀ ω, ∑ j, α j ω ≤ B) (ω : Ω) :
    ∑' j, ENNReal.ofReal (α j ω) ≤ ENNReal.ofReal B := by
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j ω)]
  exact ENNReal.ofReal_le_ofReal (hbudget ω)

/-- For finitely many registrations a real sum of nonnegative levels suffices. -/
theorem expected_falseRejections_le_adaptive_fin {n : ℕ} {H : Fin n → MeasurableSpace Ω}
    {α : Fin n → Ω → ℝ} {T R : Fin n → Set Ω} (hH : ∀ j, H j ≤ mΩ)
    (hα : ∀ j, Measurable[H j] (α j)) (hnn : ∀ j ω, 0 ≤ α j ω)
    (hT : ∀ j, MeasurableSet[H j] (T j)) (hR : ∀ j, MeasurableSet (R j))
    (hvalid : ∀ j, (T j).indicator (μ[(R j).indicator (1 : Ω → ℝ) | H j]) ≤ᵐ[μ]
      (T j).indicator (α j))
    (hbudget : ∀ ω, ∑ j, α j ω ≤ B) :
    ∫⁻ ω, ∑ j, (T j ∩ R j).indicator (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal B := by
  simpa only [tsum_fintype] using
    expected_falseRejections_le_adaptive hH hα hT hR hvalid (finite_budget hnn hbudget)

/-- A finite pathwise budget bounds the probability of any false rejection. -/
theorem familywise_error_le_adaptive_fin {n : ℕ} {H : Fin n → MeasurableSpace Ω}
    {α : Fin n → Ω → ℝ} {T R : Fin n → Set Ω} (hH : ∀ j, H j ≤ mΩ)
    (hα : ∀ j, Measurable[H j] (α j)) (hnn : ∀ j ω, 0 ≤ α j ω)
    (hT : ∀ j, MeasurableSet[H j] (T j)) (hR : ∀ j, MeasurableSet (R j))
    (hvalid : ∀ j, (T j).indicator (μ[(R j).indicator (1 : Ω → ℝ) | H j]) ≤ᵐ[μ]
      (T j).indicator (α j))
    (hbudget : ∀ ω, ∑ j, α j ω ≤ B) :
    μ (⋃ j, T j ∩ R j) ≤ ENNReal.ofReal B :=
  familywise_error_le_adaptive hH hα hT hR hvalid (finite_budget hnn hbudget)

end Savi
