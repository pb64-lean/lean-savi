import Savi.Theory.Basic

/-!
# Drift bounds on the log-wealth increments

The inequality `x - x ^ 2 ≤ log (1 + x)` for `x ≥ -1/2`, the range of the
log of one e-factor of the betting sequence at a constant stake, and the
conditional lower bound on the expected log e-factor of one unit under
conditional drift: the growth rate. The power and exhaustion bounds are
stated on these.
-/

open MeasureTheory

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The logarithm above a quadratic -/

/-- `x - x ^ 2 ≤ log (1 + x)` for `x ≥ -1/2`. -/
theorem log_one_add_ge_sub_sq {x : ℝ} (hx : -1 / 2 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  rcases le_or_gt 0 x with h0 | h0
  · have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      have : (1 + x) * (1 - x + x ^ 2) = 1 + x ^ 3 := by ring
      rw [this]
      linarith [pow_nonneg h0 3]
    linarith
  · rw [Real.le_log_iff_exp_le hpos]
    have hu : 0 ≤ -x + x ^ 2 := by nlinarith [sq_nonneg x]
    have hexp : Real.exp (x - x ^ 2) = (Real.exp (-x + x ^ 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have hq : 0 ≤ 1 + x - x ^ 2 + x ^ 3 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1 / 2) (sq_nonneg x),
        mul_nonneg (by linarith : 0 ≤ x + 1 / 2) (by linarith : 0 ≤ -x)]
    have hkey : 1 ≤ (1 + (-x + x ^ 2) + (-x + x ^ 2) ^ 2 / 2) * (1 + x) := by
      have : (1 + (-x + x ^ 2) + (-x + x ^ 2) ^ 2 / 2) * (1 + x) =
          1 + x ^ 2 / 2 * (1 + x - x ^ 2 + x ^ 3) := by ring
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg x) hq]
    calc (1 : ℝ) ≤ (1 + (-x + x ^ 2) + (-x + x ^ 2) ^ 2 / 2) * (1 + x) := hkey
      _ ≤ Real.exp (-x + x ^ 2) * (1 + x) :=
        mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hu) hpos.le

/-! ### The range of the log e-factor at a constant stake -/

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, every
e-factor of the betting sequence is positive. -/
theorem efactorSeq_pos {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    0 < efactorSeq s (fun _ _ => stake) D n ω := by
  have h1 := one_sub_le_efactorSeq h (Λ := fun _ _ => stake) (fun _ _ => hstake.1) D n ω
  beta_reduce at h1
  have h2 : (stake : ℝ) < 1 := by exact_mod_cast hstake.2
  linarith

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, the log of
every e-factor of the betting sequence is at most `log (1 + stake)`. -/
theorem log_efactorSeq_le {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ}
    (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    Real.log (efactorSeq s (fun _ _ => stake) D n ω) ≤ Real.log (1 + stake) := by
  have h1 := efactorSeq_le_one_add h (Λ := fun _ _ => stake) (fun _ _ => hstake.1) D n ω
  beta_reduce at h1
  exact Real.log_le_log (efactorSeq_pos h hstake D n ω) h1

/-- Under `0 ≤ margin < bound` and a constant stake in `[0, 1)`, the log of
every e-factor of the betting sequence is at least `log (1 - stake)`. -/
theorem log_one_sub_le_log_efactorSeq {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {stake : ℚ} (hstake : 0 ≤ stake ∧ stake < 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    Real.log (1 - stake) ≤ Real.log (efactorSeq s (fun _ _ => stake) D n ω) := by
  have h1 := one_sub_le_efactorSeq h (Λ := fun _ _ => stake) (fun _ _ => hstake.1) D n ω
  beta_reduce at h1
  have h2 : (stake : ℝ) < 1 := by exact_mod_cast hstake.2
  exact Real.log_le_log (by linarith) h1

/-! ### The conditional drift lower bound -/

/-- The conditional drift lower bound: under `0 ≤ margin < bound`, scores
measurable at admission, conditional drift `δ` (the conditional mean given
the past of the clipped score of every unit is at least `δ`, a modeling
assumption), and a constant stake in `[0, 1/2]`, the conditional mean given
`F n` of the log e-factor of unit `n + 1` is at least the growth rate. -/
theorem growthRate_le_condExp_log {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {D : ℕ → Ω → ℚ} (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1)))
    {δ : ℝ} (hdrift : ∀ n, (fun _ => δ) ≤ᵐ[μ]
      μ[fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) | F n])
    {stake : ℚ} (hstake : 0 ≤ stake ∧ stake ≤ 1 / 2) (n : ℕ) :
    (fun _ => growthRate s δ stake) ≤ᵐ[μ]
      μ[fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) | F n] := by
  -- The cast clipped score of unit `n + 1`, its bounds, measurability and integrability.
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ, X = fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) :=
    ⟨_, rfl⟩
  have hd : (fun _ => δ) ≤ᵐ[μ] μ[X | F n] := by
    rw [hX]
    exact hdrift n
  have hb0 : (0 : ℚ) ≤ s.bound := le_trans h.1 h.2.le
  have hm0 : (0 : ℝ) ≤ s.margin := by exact_mod_cast h.1
  have hmb : (s.margin : ℝ) < s.bound := by exact_mod_cast h.2
  have hB : (0 : ℝ) < s.bound + s.margin := by linarith
  have hs0 : (0 : ℝ) ≤ stake := by exact_mod_cast hstake.1
  have hs2 : (stake : ℝ) ≤ 1 / 2 := by
    have := Rat.cast_le (K := ℝ).mpr hstake.2
    push_cast at this
    exact this
  have hstake1 : 0 ≤ stake ∧ stake < 1 := ⟨hstake.1, by linarith [hstake.2]⟩
  have hXm : Measurable X := by
    rw [hX]
    exact measurable_ratCast (measurable_comp_rat ((hD n).mono (F.le _) le_rfl) (clip s.bound))
  have hXb : ∀ ω, |X ω| ≤ (s.bound : ℝ) := by
    intro ω
    rw [hX]
    exact abs_clip_cast_le hb0 _
  have hXi : Integrable X μ :=
    Integrable.of_bound hXm.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact hXb ω)
  have hXr : ∀ ω, -1 ≤ (X ω - s.margin) / (s.bound + s.margin) ∧
      (X ω - s.margin) / (s.bound + s.margin) ≤ 1 := by
    intro ω
    have hq := clip_sub_margin_div_mem h (D (n + 1) ω)
    rw [hX]
    constructor
    · have h1 := Rat.cast_le (K := ℝ).mpr hq.1
      push_cast at h1
      exact h1
    · have h1 := Rat.cast_le (K := ℝ).mpr hq.2
      push_cast at h1
      exact h1
  -- The e-factor of unit `n + 1` is `1 + c * (X - margin)` with `c = stake / (bound + margin)`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (stake : ℝ) / (s.bound + s.margin) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg hs0 hB.le
  have hE : ∀ ω, efactorSeq s (fun _ _ => stake) D (n + 1) ω = 1 + c * (X ω - s.margin) := by
    intro ω
    rw [hX, hc]
    simp only [efactorSeq, betFactor_cast]
    ring
  -- Pointwise, the log e-factor is at least `c * (X - margin) - stake ^ 2`.
  have hpt : ∀ ω, c * (X ω - s.margin) - (stake : ℝ) ^ 2 ≤
      Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) := by
    intro ω
    rw [hE ω]
    have hr := hXr ω
    have hx_eq : c * (X ω - s.margin) =
        (stake : ℝ) * ((X ω - s.margin) / (s.bound + s.margin)) := by
      rw [hc]
      ring
    have hxl : -(stake : ℝ) ≤ c * (X ω - s.margin) := by
      rw [hx_eq]
      have := mul_le_mul_of_nonneg_left hr.1 hs0
      linarith
    have hxu : c * (X ω - s.margin) ≤ stake := by
      rw [hx_eq]
      have := mul_le_mul_of_nonneg_left hr.2 hs0
      linarith
    have hsq : (c * (X ω - s.margin)) ^ 2 ≤ (stake : ℝ) ^ 2 := sq_le_sq' hxl hxu
    have hlog := log_one_add_ge_sub_sq (x := c * (X ω - s.margin)) (by linarith)
    linarith
  -- Integrability of the log e-factor, bounded by the range of the log e-factor.
  have hEm : Measurable (efactorSeq s (fun _ _ => stake) D (n + 1)) :=
    ((efactorSeq_stronglyMeasurable s (Λ := fun _ _ => stake) (n := n) measurable_const
      (hD n)).mono (F.le _)).measurable
  have hLm : Measurable fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) :=
    Real.measurable_log.comp hEm
  have hLi : Integrable (fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω)) μ :=
    Integrable.of_bound hLm.aestronglyMeasurable
      (|Real.log (1 - (stake : ℝ))| + |Real.log (1 + (stake : ℝ))|) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        have h1 := log_one_sub_le_log_efactorSeq h hstake1 D (n + 1) ω
        have h2 := log_efactorSeq_le h hstake1 D (n + 1) ω
        constructor
        · linarith [neg_abs_le (Real.log (1 - (stake : ℝ))),
            abs_nonneg (Real.log (1 + (stake : ℝ)))]
        · linarith [le_abs_self (Real.log (1 + (stake : ℝ))),
            abs_nonneg (Real.log (1 - (stake : ℝ)))])
  -- The lower bound as `c • X - K` with the constant `K = c * margin + stake ^ 2`.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c * s.margin + (stake : ℝ) ^ 2 := ⟨_, rfl⟩
  have hgi : Integrable (c • X - fun _ => K) μ := (hXi.smul c).sub (integrable_const K)
  have hmono : μ[c • X - fun _ => K | F n] ≤ᵐ[μ]
      μ[fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (n + 1) ω) | F n] :=
    condExp_mono hgi hLi (ae_of_all _ fun ω => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hK]
      linarith [hpt ω])
  have h1 : μ[c • X - fun _ => K | F n] =ᵐ[μ] μ[c • X | F n] - μ[fun _ => K | F n] :=
    condExp_sub (hXi.smul c) (integrable_const K) (F n)
  have h2 : μ[c • X | F n] =ᵐ[μ] c • μ[X | F n] := condExp_smul c X (F n)
  have h3 : μ[fun _ => K | F n] = fun _ => K := condExp_const (F.le n) K
  have hfirst : (fun _ => growthRate s δ stake) ≤ᵐ[μ] μ[c • X - fun _ => K | F n] := by
    filter_upwards [h1, h2, hd] with ω h1ω h2ω hdω
    have hδ' : δ ≤ μ[X | F n] ω := hdω
    have hmul : c * δ ≤ c * μ[X | F n] ω := mul_le_mul_of_nonneg_left hδ' hc0
    have hg : growthRate s δ stake = c * (δ - s.margin) - (stake : ℝ) ^ 2 := by
      rw [growthRate, hc]
      ring
    simp only [h1ω, h2ω, h3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg, hK]
    linarith
  exact hfirst.trans hmono

end Savi.Theory
