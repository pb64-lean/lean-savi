import Savi.Theory.Basic
import Savi.Theory.Drift
import Mathlib.Probability.Moments.SubGaussian

/-!
# Exhaustion

Under conditional drift above the margin, the probability that the evidence
of a constant grid stays below the rejection threshold through the registered
maximum is exponentially small in the maximum. The log-wealth of one grid
component is the sum of the logs of its e-factors, each of bounded range and
with conditional mean given the past at least the growth rate. Centered at a
version of that conditional mean, each log e-factor is conditionally
sub-Gaussian by Hoeffding's lemma applied under the conditional expectation
kernel, and the Azuma–Hoeffding inequality bounds the probability that the
log-wealth falls short of the threshold.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Savi.Theory

section Kernel

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω}

/-! ### Bounded variables under the conditional expectation kernel -/

/-- A bounded variable measurable with respect to `m` is, for `μ.trim hm`-almost
every `ω'`, almost surely equal to its value at `ω'` under the conditional
expectation kernel at `ω'`: under that kernel its mean is `g ω'` and its mean
square is `g ω' ^ 2`, so its variance vanishes. -/
theorem ae_ae_condExpKernel_eq_of_stronglyMeasurable [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    ∀ᵐ ω' ∂(μ.trim hm), g =ᵐ[condExpKernel μ m ω'] fun _ => g ω' := by
  have hgm : Measurable[mΩ] g := (hg.mono hm).measurable
  have hg2m : Measurable[mΩ] fun ω => g ω ^ 2 := hgm.pow_const 2
  have hbound : ∀ ω, ‖g ω‖ ≤ C := fun ω => by rw [Real.norm_eq_abs]; exact hgC ω
  have hbound2 : ∀ ω, ‖g ω ^ 2‖ ≤ C ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgC ω) 2
  have hgi : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ hbound)
  have hg2i : Integrable (fun ω => g ω ^ 2) μ :=
    Integrable.of_bound hg2m.aestronglyMeasurable (C ^ 2) (ae_of_all _ hbound2)
  have h1 : g =ᵐ[μ.trim hm] fun ω' => ∫ ω, g ω ∂(condExpKernel μ m ω') := by
    have := condExp_ae_eq_trim_integral_condExpKernel hm hgi
    rwa [condExp_of_stronglyMeasurable hm hg hgi] at this
  have h2 : (fun ω => g ω ^ 2) =ᵐ[μ.trim hm]
      fun ω' => ∫ ω, g ω ^ 2 ∂(condExpKernel μ m ω') := by
    have := condExp_ae_eq_trim_integral_condExpKernel hm hg2i
    rwa [condExp_of_stronglyMeasurable hm (f := fun ω => g ω ^ 2) (hg.pow 2) hg2i] at this
  filter_upwards [h1, h2] with ω' h1 h2
  have h1' : g ω' = ∫ ω, g ω ∂(condExpKernel μ m ω') := h1
  have h2' : g ω' ^ 2 = ∫ ω, g ω ^ 2 ∂(condExpKernel μ m ω') := h2
  have hgi' : Integrable g (condExpKernel μ m ω') :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ hbound)
  have hg2i' : Integrable (fun ω => g ω ^ 2) (condExpKernel μ m ω') :=
    Integrable.of_bound hg2m.aestronglyMeasurable (C ^ 2) (ae_of_all _ hbound2)
  have hsq : (fun ω => (g ω - g ω') ^ 2) =
      fun ω => (g ω ^ 2 - 2 * g ω' * g ω) + g ω' ^ 2 := by
    funext ω
    ring
  have hlin : Integrable (fun ω => 2 * g ω' * g ω) (condExpKernel μ m ω') :=
    hgi'.const_mul (2 * g ω')
  have hA : Integrable (fun ω => g ω ^ 2 - 2 * g ω' * g ω) (condExpKernel μ m ω') :=
    hg2i'.sub hlin
  have hB : Integrable (fun ω => (g ω - g ω') ^ 2) (condExpKernel μ m ω') := by
    rw [hsq]
    exact hA.add (integrable_const _)
  have hint : ∫ ω, (g ω - g ω') ^ 2 ∂(condExpKernel μ m ω') = 0 := by
    rw [hsq, integral_add hA (integrable_const _), integral_sub hg2i' hlin, integral_const_mul,
      integral_const, probReal_univ, one_smul, ← h1', ← h2']
    ring
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (g ω - g ω')) hB).mp hint
  filter_upwards [hzero] with ω hω
  have hω' : (g ω - g ω') ^ 2 = 0 := hω
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hω')

/-- Hoeffding's lemma under the conditional expectation kernel: a variable `L`
with values in `[a, b]`, centered at a version `g` of its conditional mean
given `m` that is measurable with respect to `m` and takes values in `[a, b]`,
is conditionally sub-Gaussian given `m` with parameter `((b - a) / 2) ^ 2`.
Under the kernel at almost every `ω'`, `g` is the constant `g ω'`, so `g - L`
has mean zero and lies in an interval of width `b - a`. -/
theorem hasCondSubgaussianMGF_sub_of_mem_Icc [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {L g : Ω → ℝ}
    (hL : Measurable[mΩ] L) {a b : ℝ} (hLab : ∀ ω, L ω ∈ Set.Icc a b)
    (hg : StronglyMeasurable[m] g)
    (hgab : ∀ ω, g ω ∈ Set.Icc a b) (hgL : μ[L | m] =ᵐ[μ] g) :
    HasCondSubgaussianMGF m hm (fun ω => g ω - L ω) ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hgm : Measurable[mΩ] g := (hg.mono hm).measurable
  have hLi : Integrable L μ := Integrable.of_mem_Icc a b hL.aemeasurable (ae_of_all _ hLab)
  have hC : ∀ ω, |g ω| ≤ max |a| |b| := fun ω => by
    rcases hgab ω with ⟨h1, h2⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hgL' : g =ᵐ[μ.trim hm] fun ω' => ∫ ω, L ω ∂(condExpKernel μ m ω') :=
    (StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp hg
      hgL).symm.trans (condExp_ae_eq_trim_integral_condExpKernel hm hLi)
  have hconst := ae_ae_condExpKernel_eq_of_stronglyMeasurable (μ := μ) hm hg hC
  refine Kernel.HasSubgaussianMGF.mk (fun t => ?_) ?_
  · rw [condExpKernel_comp_trim (μ := μ) hm]
    exact integrable_exp_mul_of_mem_Icc (a := a - b) (b := b - a) (hgm.sub hL).aemeasurable
      (ae_of_all _ fun ω => ⟨by linarith [(hgab ω).1, (hLab ω).2],
        by linarith [(hgab ω).2, (hLab ω).1]⟩)
  · filter_upwards [hgL', hconst] with ω' hgL' hconst
    intro t
    have hgL'' : g ω' = ∫ ω, L ω ∂(condExpKernel μ m ω') := hgL'
    have hgi' : Integrable g (condExpKernel μ m ω') :=
      Integrable.of_bound hgm.aestronglyMeasurable (max |a| |b|)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
    have hLi' : Integrable L (condExpKernel μ m ω') :=
      Integrable.of_mem_Icc a b hL.aemeasurable (ae_of_all _ hLab)
    have hX : HasSubgaussianMGF (fun ω => g ω - L ω) ((‖(g ω' - a) - (g ω' - b)‖₊ / 2) ^ 2)
        (condExpKernel μ m ω') := by
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hgm.sub hL).aemeasurable ?_ ?_
      · filter_upwards [hconst] with ω hω
        have hω' : g ω = g ω' := hω
        exact ⟨by rw [hω']; linarith [(hLab ω).2], by rw [hω']; linarith [(hLab ω).1]⟩
      · rw [integral_sub hgi' hLi', integral_congr_ae hconst, integral_const, probReal_univ,
          one_smul]
        exact sub_eq_zero.mpr hgL''
    have hnorm : ‖(g ω' - a) - (g ω' - b)‖₊ = ‖b - a‖₊ := by
      congr 1
      ring
    rw [hnorm] at hX
    exact hX.mgf_le t

/-! ### The clip of a conditional mean -/

/-- The conditional mean given `m` of a variable with values in `[a, b]` agrees
almost everywhere with its own clip to `[a, b]`, a version measurable with
respect to `m` with values in `[a, b]`. -/
theorem condExp_ae_eq_clip {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {L : Ω → ℝ} (hL : Integrable L μ) {a b : ℝ} (hLab : ∀ ω, L ω ∈ Set.Icc a b) :
    μ[L | m] =ᵐ[μ] fun ω => max a (min b (μ[L | m] ω)) := by
  have h1 : (fun _ => a) ≤ᵐ[μ] μ[L | m] := by
    have := condExp_mono (μ := μ) (m := m) (integrable_const a) hL
      (ae_of_all _ fun ω => (hLab ω).1)
    rwa [condExp_const hm] at this
  have h2 : μ[L | m] ≤ᵐ[μ] fun _ => b := by
    have := condExp_mono (μ := μ) (m := m) hL (integrable_const b)
      (ae_of_all _ fun ω => (hLab ω).2)
    rwa [condExp_const hm] at this
  filter_upwards [h1, h2] with ω h1 h2
  have h1' : a ≤ μ[L | m] ω := h1
  have h2' : μ[L | m] ω ≤ b := h2
  rw [min_eq_right h2', max_eq_right h1']

end Kernel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Centered increments and the Azuma–Hoeffding inequality -/

/-- The increments `L` centered at the versions `g` of their conditional means,
shifted by one step so that index `0` is zero: index `i + 1` carries
`g i - L i`. -/
def centeredIncrement (g L : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => g i ω - L i ω

/-- The centered increment at index `0` is zero. -/
theorem centeredIncrement_zero (g L : ℕ → Ω → ℝ) : centeredIncrement g L 0 = fun _ => 0 := rfl

/-- The centered increment at index `i + 1` is `g i - L i`. -/
theorem centeredIncrement_succ (g L : ℕ → Ω → ℝ) (i : ℕ) :
    centeredIncrement g L (i + 1) = fun ω => g i ω - L i ω := rfl

/-- The sum of the first `N + 1` centered increments is the sum over the first
`N` steps of `g i - L i`. -/
theorem sum_centeredIncrement (g L : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (N + 1), centeredIncrement g L i ω =
      ∑ i ∈ Finset.range N, (g i ω - L i ω) := by
  rw [Finset.sum_range_succ']
  simp only [centeredIncrement_succ, centeredIncrement_zero, add_zero]

/-- The Azuma–Hoeffding inequality for increments of bounded range: when the
increment `L i` is measurable at time `i + 1` with values in `[a, b]`, and
`g i` is a version of its conditional mean given `F i` that is measurable at
time `i` with values in `[a, b]`, the sum over the first `N` steps of
`g i - L i` reaches `ε ≥ 0` with probability at most
`exp (-ε ^ 2 / (2 N ((b - a) / 2) ^ 2))`. -/
theorem measureReal_sum_sub_ge_le [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {L g : ℕ → Ω → ℝ} (hL : ∀ i, StronglyMeasurable[F (i + 1)] (L i))
    {a b : ℝ} (hLab : ∀ i ω, L i ω ∈ Set.Icc a b) (hg : ∀ i, StronglyMeasurable[F i] (g i))
    (hgab : ∀ i ω, g i ω ∈ Set.Icc a b) (hgL : ∀ i, μ[L i | F i] =ᵐ[μ] g i) (N : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range N, (g i ω - L i ω)} ≤
      Real.exp (-ε ^ 2 / (2 * (N * ((b - a) / 2) ^ 2))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : NNReal, κ = (‖b - a‖₊ / 2) ^ 2 := ⟨_, rfl⟩
  have hadapted : StronglyAdapted F (centeredIncrement g L) := by
    intro i
    cases i with
    | zero => rw [centeredIncrement_zero]; exact stronglyMeasurable_const
    | succ i => rw [centeredIncrement_succ]; exact ((hg i).mono (F.mono (Nat.le_succ i))).sub (hL i)
  have h0 : HasSubgaussianMGF (centeredIncrement g L 0)
      (if (0 : ℕ) = 0 then (0 : NNReal) else κ) μ := by
    rw [ite_eq_left rfl, centeredIncrement_zero]
    exact HasSubgaussianMGF.fun_zero
  have hsubG : ∀ i < (N + 1) - 1, HasCondSubgaussianMGF (F i) (F.le i)
      (centeredIncrement g L (i + 1)) (if i + 1 = 0 then (0 : NNReal) else κ) μ := by
    intro i _
    rw [ite_eq_right (Nat.add_one_ne_zero i), centeredIncrement_succ, hκ]
    exact hasCondSubgaussianMGF_sub_of_mem_Icc (F.le i) ((hL i).mono (F.le _)).measurable (hLab i)
      (hg i) (hgab i) (hgL i)
  have hazuma := measure_sum_ge_le_of_hasCondSubgaussianMGF
    (cY := fun i => if i = 0 then (0 : NNReal) else κ) hadapted h0 (N + 1) hsubG hε
  have hset : {ω | ε ≤ ∑ i ∈ Finset.range (N + 1), centeredIncrement g L i ω} =
      {ω | ε ≤ ∑ i ∈ Finset.range N, (g i ω - L i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_centeredIncrement]
  have hpar : ((∑ i ∈ Finset.range (N + 1),
      (if i = 0 then (0 : NNReal) else κ) : NNReal) : ℝ) = N * ((b - a) / 2) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
      add_zero, hκ]
    push_cast
    rw [nsmul_eq_mul, Real.norm_eq_abs, div_pow, div_pow, sq_abs]
  rw [hset] at hazuma
  refine hazuma.trans (le_of_eq ?_)
  rw [hpar]

/-! ### The component wealth against the evidence -/

/-- Under `0 ≤ margin < bound`, the wealth of one component of the constant grid
is at most the number of components times the evidence process: the evidence
is the mean over the components of their nonnegative wealths. -/
theorem wealth_le_length_mul_evidenceProcess {s : StudySpec}
    (hb : 0 ≤ s.margin ∧ s.margin < s.bound) {stake : ℚ} (hstake : stake ∈ s.stakes.components)
    (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    wealth (efactorSeq s (fun _ _ => stake) D) n ω ≤
      s.stakes.components.length * evidenceProcess s D n ω := by
  have hK : (0 : ℝ) < s.stakes.components.length := by
    exact_mod_cast List.length_pos_of_mem hstake
  have hnn : ∀ x ∈ s.stakes.components.map
      fun st => wealth (efactorSeq s (fun _ _ => st) D) n ω, 0 ≤ x := by
    intro x hx
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
    have hst' := StakePolicy.mem_components hst
    exact wealth_nonneg
      (fun i ω => efactorSeq_nonneg hb (fun _ _ => ⟨hst'.1.le, hst'.2⟩) D (i + 1) ω) n ω
  have hle := List.single_le_sum hnn _ (List.mem_map_of_mem hstake)
  simp only [evidenceProcess, mixture]
  calc wealth (efactorSeq s (fun _ _ => stake) D) n ω
      ≤ (s.stakes.components.map fun st => wealth (efactorSeq s (fun _ _ => st) D) n ω).sum :=
        hle
    _ = s.stakes.components.length *
        ((s.stakes.components.map fun st => wealth (efactorSeq s (fun _ _ => st) D) n ω).sum /
          s.stakes.components.length) := by
        field_simp

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under a valid scored or paired specification,
scores measurable at admission, conditional drift `δ` (the conditional mean
given the past of the clipped score of every unit is at least `δ`), a
component `stake ≤ 1 / 2` of the constant grid, and a registered maximum with
`2 log (K / alpha) ≤ maxAdmitted · growthRate` for `K` the number of
components, which makes the growth rate positive since `K / alpha > 1`, the
probability that the evidence of the constant grid stays below `1 / alpha`
at every prefix length up to the registered maximum is at most
`exp (-(azumaExponent s δ stake) · maxAdmitted)`. In the paired design the
score is the difference of the two clipped arm scores. The measurability of the
scores at admission and the conditional drift are modeling assumptions on the
probability model. On that event the log-wealth
of the component stays below `log (K / alpha)`, while its increments, centered
at their conditional means, are conditionally sub-Gaussian with parameter
`(log ((1 + stake) / (1 - stake)) / 2) ^ 2` and their conditional means are at
least the growth rate; the Azuma–Hoeffding inequality bounds the shortfall.
The standard Borel structure on the outcomes is what the conditional
expectation kernel needs. -/
theorem notCrossed_by_max_le {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    {F : Filtration ℕ mΩ} {s : StudySpec} (hs : s.Valid)
    (hdesign : s.design = .scored ∨ s.design = .paired)
    {D : ℕ → Ω → ℚ} (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1)))
    {δ : ℝ} (hdrift : ∀ n, (fun _ => δ) ≤ᵐ[μ]
      μ[fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) | F n])
    {stake : ℚ} (hstake : stake ∈ s.stakes.components) (hhalf : stake ≤ 1 / 2)
    (hmax : 2 * Real.log ((s.stakes.components.length : ℝ) / s.alpha) ≤
      s.maxAdmitted * growthRate s δ stake) :
    μ {ω | ∀ n ≤ s.maxAdmitted,
        s.evidence s.stakes.components (prefixInputs D n ω) < 1 / s.alpha}
      ≤ ENNReal.ofReal (Real.exp (-(azumaExponent s δ stake) * s.maxAdmitted)) := by
  -- validity, the stake and the constants
  have hb : 0 ≤ s.margin ∧ s.margin < s.bound := by
    rcases hs.bound with h | h
    · simp [h] at hdesign
    · exact ⟨h.2.1, h.2.2⟩
  have hst := StakePolicy.mem_components hstake
  have hstake1 : 0 ≤ stake ∧ stake < 1 := ⟨hst.1.le, by linarith⟩
  have hstake2 : 0 ≤ stake ∧ stake ≤ 1 / 2 := ⟨hst.1.le, hhalf⟩
  have hs0 : (0 : ℝ) < stake := by exact_mod_cast hst.1
  have hs1 : (stake : ℝ) < 1 := by exact_mod_cast hstake1.2
  have hα : (0 : ℝ) < s.alpha := by exact_mod_cast hs.alpha.1
  set N := s.maxAdmitted with hN
  set K := s.stakes.components.length with hK
  have hKr : (0 : ℝ) < K := by exact_mod_cast List.length_pos_of_mem hstake
  -- the lower bound on the maximum makes the growth rate positive
  have hα1 : (s.alpha : ℝ) < 1 := by exact_mod_cast hs.alpha.2
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (List.length_pos_of_mem hstake)
  have hLgpos : 0 < Real.log ((K : ℝ) / s.alpha) :=
    Real.log_pos ((one_lt_div hα).mpr (by linarith))
  have hgrowth : 0 < growthRate s δ stake := by
    by_contra hg
    have hg' := not_lt.mp hg
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = growthRate s δ stake := ⟨_, rfl⟩
  rw [← hg] at hgrowth hmax
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log ((K : ℝ) / s.alpha) := ⟨_, rfl⟩
  rw [← hLg] at hmax
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = N * g - Lg := ⟨_, rfl⟩
  have hNg : 0 ≤ (N : ℝ) * g := by positivity
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  -- the range of one log e-factor
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log (1 - stake) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = Real.log (1 + stake) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = b - a := ⟨_, rfl⟩
  have hab : a ≤ b := by
    rw [ha, hb']
    exact Real.log_le_log (by linarith) (by linarith)
  have hclog : Real.log ((1 + stake) / (1 - stake)) = c := by
    rw [hc, ha, hb', Real.log_div (by linarith) (by linarith)]
  have hcpos : 0 < c := by
    rw [← hclog]
    exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  -- the log e-factors and the versions of their conditional means
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Ω → ℝ,
      L = fun i ω => Real.log (efactorSeq s (fun _ _ => stake) D (i + 1) ω) := ⟨_, rfl⟩
  have hLab : ∀ i ω, L i ω ∈ Set.Icc a b := fun i ω => by
    simp only [hL, ha, hb']
    exact ⟨log_one_sub_le_log_efactorSeq hb hstake1 D (i + 1) ω,
      log_efactorSeq_le hb hstake1 D (i + 1) ω⟩
  have hLm : ∀ i, StronglyMeasurable[F (i + 1)] (L i) := fun i => by
    simp only [hL]
    exact (Real.measurable_log.comp (efactorSeq_stronglyMeasurable s (Λ := fun _ _ => stake)
      measurable_const (hD i)).measurable).stronglyMeasurable
  have hLi : ∀ i, Integrable (L i) μ := fun i =>
    Integrable.of_mem_Icc a b ((hLm i).mono (F.le _)).measurable.aemeasurable
      (ae_of_all _ (hLab i))
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Ω → ℝ, G = fun i ω => max a (min b (μ[L i | F i] ω)) := ⟨_, rfl⟩
  have hGm : ∀ i, StronglyMeasurable[F i] (G i) := fun i => by
    simp only [hG]
    exact (measurable_const.max
      (measurable_const.min (stronglyMeasurable_condExp (m := F i)).measurable)).stronglyMeasurable
  have hGab : ∀ i ω, G i ω ∈ Set.Icc a b := fun i ω => by
    simp only [hG]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGL : ∀ i, μ[L i | F i] =ᵐ[μ] G i := fun i => by
    simp only [hG]
    exact condExp_ae_eq_clip (F.le i) (hLi i) (hLab i)
  -- the growth rate bounds the versions of the conditional means
  have hGge : ∀ᵐ ω ∂μ, ∀ i, g ≤ G i ω := by
    rw [ae_all_iff]
    intro i
    have h1 := growthRate_le_condExp_log hb hD hdrift hstake2 i
    have h2 := hGL i
    simp only [hL] at h2
    rw [← hg] at h1
    filter_upwards [h1, h2] with ω h1 h2
    have h1' : g ≤ μ[fun ω => Real.log (efactorSeq s (fun _ _ => stake) D (i + 1) ω) | F i] ω :=
      h1
    rw [← h2]
    exact h1'
  -- the event of no crossing lies in the event of a shortfall of the centered sum
  have hincl : {ω | ∀ n ≤ N, s.evidence s.stakes.components (prefixInputs D n ω) < 1 / s.alpha}
      ≤ᵐ[μ] {ω | ε ≤ ∑ i ∈ Finset.range N, (G i ω - L i ω)} := by
    filter_upwards [hGge] with ω hGω hA
    have hA' : ∀ n ≤ N, s.evidence s.stakes.components (prefixInputs D n ω) < 1 / s.alpha := hA
    have hev : evidenceProcess s D N ω < s.threshold := by
      rw [evidenceProcess_eq_cast, ← threshold_cast]
      exact Rat.cast_lt.mpr (hA' N le_rfl)
    have hW : wealth (efactorSeq s (fun _ _ => stake) D) N ω < (K : ℝ) / s.alpha := by
      calc wealth (efactorSeq s (fun _ _ => stake) D) N ω
          ≤ K * evidenceProcess s D N ω := wealth_le_length_mul_evidenceProcess hb hstake D N ω
        _ < K * s.threshold := mul_lt_mul_of_pos_left hev hKr
        _ = K / s.alpha := by rw [StudySpec.threshold, mul_one_div]
    have hWpos : 0 < wealth (efactorSeq s (fun _ _ => stake) D) N ω :=
      Finset.prod_pos fun i _ => efactorSeq_pos hb hstake1 D (i + 1) ω
    have hlog : Real.log (wealth (efactorSeq s (fun _ _ => stake) D) N ω) < Lg := by
      rw [hLg]
      exact Real.log_lt_log hWpos hW
    have hlogsum : Real.log (wealth (efactorSeq s (fun _ _ => stake) D) N ω) =
        ∑ i ∈ Finset.range N, L i ω := by
      rw [wealth, Real.log_prod fun i _ => (efactorSeq_pos hb hstake1 D (i + 1) ω).ne']
      simp only [hL]
    have hGsum : (N : ℝ) * g ≤ ∑ i ∈ Finset.range N, G i ω := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hGω i
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    show ε ≤ ∑ i ∈ Finset.range N, (G i ω - L i ω)
    rw [Finset.sum_sub_distrib, hε]
    linarith
  -- the Azuma–Hoeffding bound and the exponent
  have hazuma := measureReal_sum_sub_ge_le hLm hLab hGm hGab hGL N hε0
  rw [← hc] at hazuma
  have hexp : Real.exp (-ε ^ 2 / (2 * (N * (c / 2) ^ 2))) ≤
      Real.exp (-(azumaExponent s δ stake) * N) := by
    rw [Real.exp_le_exp, azumaExponent, hclog, ← hg]
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hNg2 : (N : ℝ) * g ≤ 2 * ε := by rw [hε]; linarith
      have hsq : ((N : ℝ) * g) ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ hNg hNg2 2
      have hden : (0 : ℝ) < 2 * (N * (c / 2) ^ 2) := by positivity
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden]
      have hlhs : g ^ 2 / (2 * c ^ 2) * N * (2 * (N * (c / 2) ^ 2)) = ((N : ℝ) * g) ^ 2 / 4 := by
        field_simp
        ring
      rw [hlhs]
      linarith [hsq, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
  calc μ {ω | ∀ n ≤ N, s.evidence s.stakes.components (prefixInputs D n ω) < 1 / s.alpha}
      ≤ μ {ω | ε ≤ ∑ i ∈ Finset.range N, (G i ω - L i ω)} := measure_mono_ae hincl
    _ = ENNReal.ofReal (μ.real {ω | ε ≤ ∑ i ∈ Finset.range N, (G i ω - L i ω)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (N * (c / 2) ^ 2)))) :=
        ENNReal.ofReal_le_ofReal hazuma
    _ ≤ ENNReal.ofReal (Real.exp (-(azumaExponent s δ stake) * N)) :=
        ENNReal.ofReal_le_ofReal hexp

end Savi

end
