import Savi.Theory.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The wealth and its mixtures as supermartingales

Under the e-factor null the wealth of one stake component, the product of
its e-factors, is a supermartingale, and the mean over the stake components
of supermartingales is a supermartingale. Together they make the evidence
process of a constant grid a supermartingale, which is what the anytime
guarantee is drawn from.
-/

open MeasureTheory

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The wealth under the e-factor null -/

/-- Under the e-factor null, the wealth after `n` admissions is bounded
above, uniformly over the outcomes. -/
theorem wealth_bounded {μ : Measure Ω} {F : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ}
    (h : EFactorNull μ F E) (n : ℕ) : ∃ C : ℝ, ∀ ω, wealth E n ω ≤ C := by
  induction n with
  | zero => exact ⟨1, fun ω => (wealth_zero E ω).le⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨K, hK⟩ := h.bounded n
    refine ⟨max C 0 * max K 0, fun ω => ?_⟩
    rw [wealth_succ]
    exact mul_le_mul (le_max_of_le_left (hC ω)) (le_max_of_le_left (hK ω)) (h.nonneg n ω)
      (le_max_right C 0)

/-- Under the e-factor null on a finite measure, the wealth after `n`
admissions is integrable. -/
theorem wealth_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (h : EFactorNull μ F E) (n : ℕ) : Integrable (wealth E n) μ := by
  obtain ⟨C, hC⟩ := wealth_bounded h n
  refine Integrable.of_bound
    ((wealth_stronglyMeasurable h.stronglyMeasurable n).mono (F.le n)).aestronglyMeasurable C
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wealth_nonneg h.nonneg n ω)]
  exact hC ω

/-- Under the e-factor null on a finite measure, the conditional expectation
given the past `F n` of the wealth after `n + 1` admissions is at most the
wealth after `n` admissions: the wealth after `n` admissions is measurable
at time `n` and nonnegative, and the e-factor of unit `n + 1` has
conditional expectation at most one. -/
theorem condExp_wealth_succ_le {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (h : EFactorNull μ F E) (n : ℕ) :
    μ[wealth E (n + 1) | F n] ≤ᵐ[μ] wealth E n := by
  have hfun : wealth E (n + 1) = wealth E n * E (n + 1) := funext (wealth_succ E n)
  have hint : Integrable (wealth E n * E (n + 1)) μ := hfun ▸ wealth_integrable h (n + 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (wealth_stronglyMeasurable h.stronglyMeasurable n) hint (h.integrable n)
  rw [hfun]
  filter_upwards [hpull, h.null n] with ω hω hle
  rw [hω, Pi.mul_apply]
  calc wealth E n ω * (μ[E (n + 1) | F n]) ω
      ≤ wealth E n ω * 1 := mul_le_mul_of_nonneg_left hle (wealth_nonneg h.nonneg n ω)
    _ = wealth E n ω := mul_one _

/-! ### Sums of supermartingales -/

/-- The sum over the components, stakes or stake rules, of one supermartingale
per component is a supermartingale. -/
theorem sum_supermartingale {μ : Measure Ω} {F : Filtration ℕ mΩ} {ι : Type*}
    {components : List ι} {W : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ components, Supermartingale (W i) F μ) :
    Supermartingale (fun n ω => (components.map fun i => W i n ω).sum) F μ := by
  induction components with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (martingale_zero ℝ F μ).supermartingale
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- The mean over the components, stakes or stake rules, of one
supermartingale per component is a supermartingale. For the empty list of
components the mean is the zero process, so no nonemptiness is required. -/
theorem mean_supermartingale {μ : Measure Ω} {F : Filtration ℕ mΩ} {ι : Type*}
    {components : List ι} {W : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ components, Supermartingale (W i) F μ) :
    Supermartingale (mixture components W) F μ := by
  have hsum := sum_supermartingale h
  have hfun : mixture components W =
      (components.length : ℝ)⁻¹ • fun n ω => (components.map fun i => W i n ω).sum := by
    funext n ω
    simp only [mixture, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfun]
  exact hsum.smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))

end Savi.Theory

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under the e-factor null on a finite measure, the wealth process, the
product of the e-factors of the admitted units, is a supermartingale for the
filtration the null is conditioned on. The e-factor null is the modeling
assumption; it carries the adaptedness, nonnegativity and boundedness of the
e-factors that the supermartingale needs. -/
theorem product_supermartingale {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (hnull : EFactorNull μ F E) :
    Supermartingale (fun n ω => ∏ i ∈ Finset.range n, E (i + 1) ω) F μ :=
  supermartingale_nat (Theory.wealth_stronglyMeasurable hnull.stronglyMeasurable)
    (Theory.wealth_integrable hnull) (Theory.condExp_wealth_succ_le hnull)

/-- The mean over the stake components of one supermartingale per component
is a supermartingale. For the empty list of components the mean is the zero
process, so no nonemptiness is required, and no finiteness of the measure is
needed. -/
theorem mixture_supermartingale {μ : Measure Ω} {F : Filtration ℕ mΩ}
    {stakes : List ℚ} {W : ℚ → ℕ → Ω → ℝ}
    (h : ∀ stake ∈ stakes, Supermartingale (W stake) F μ) :
    Supermartingale (fun n ω => (stakes.map fun stake => W stake n ω).sum / stakes.length) F μ :=
  Theory.mean_supermartingale h

end Savi
