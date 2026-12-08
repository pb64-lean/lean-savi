import Savi.Theory.Basic

/-!
# Ville's inequality

A nonnegative supermartingale starting at one reaches a level `a > 0` at some
time with probability at most `1 / a`. Within a finite horizon the bound is
optional stopping at the first crossing, together with Markov's inequality on
the stopped value; the full statement is the monotone limit over horizons.
The mixture form applies it to the mean over the stake components of
component processes starting at one, the shape of the evidence process.
-/

open MeasureTheory

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Within the first `N` steps, a nonnegative supermartingale starting at one
reaches `a > 0` with probability at most `1 / a`: the first crossing at or
before `N` is a bounded stopping time, the stopped value has expectation at
most one by optional stopping and is at least `a` on the crossing event, and
Markov's inequality bounds the event. -/
theorem measure_crossing_within_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X F μ) (h0 : ∀ ω, X 0 ω = 1)
    (hnn : ∀ n ω, 0 ≤ X n ω) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    μ {ω | ∃ n ≤ N, a ≤ X n ω} ≤ ENNReal.ofReal (1 / a) := by
  -- the first crossing at or before `N`, as a stopping time bounded by `N`
  set τ : Ω → ℕ∞ := fun ω => ((hittingBtwn X (Set.Ici a) 0 N ω : ℕ) : ℕ∞)
  have hτ : IsStoppingTime F τ :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ (N : ℕ∞) := fun ω => by
    show ((hittingBtwn X (Set.Ici a) 0 N ω : ℕ) : ℕ∞) ≤ (N : ℕ∞)
    exact ENat.natCast_le_natCast.mpr (hittingBtwn_le ω)
  -- optional stopping for the submartingale `-X`: the stopped value has mean at most `X 0 = 1`
  have hstop : ∫ ω, stoppedValue X τ ω ∂μ ≤ 1 := by
    have h := hX.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
      (fun ω => by
        show ((0 : ℕ) : ℕ∞) ≤ ((hittingBtwn X (Set.Ici a) 0 N ω : ℕ) : ℕ∞)
        exact ENat.natCast_le_natCast.mpr (Nat.zero_le _))
      hbdd
    rw [stoppedValue_const] at h
    have hneg : stoppedValue (-X) τ = -stoppedValue X τ := rfl
    have hX0 : (-X) 0 = fun _ => (-1 : ℝ) := by
      funext ω
      simp [h0]
    rw [hneg, hX0, integral_neg'] at h
    simp at h
    linarith
  -- on the crossing event the stopped value is at least `a`
  have hsub : {ω | ∃ n ≤ N, a ≤ X n ω} ⊆ {ω | a ≤ stoppedValue X τ ω} := by
    intro ω ⟨n, hn, hle⟩
    exact stoppedValue_hittingBtwn_mem ⟨n, ⟨Nat.zero_le n, hn⟩, hle⟩
  -- Markov's inequality on the nonnegative stopped value
  have hint : Integrable (stoppedValue X τ) μ :=
    integrable_stoppedValue ℕ hτ hX.integrable hbdd
  have hpos : (0 : Ω → ℝ) ≤ᵐ[μ] stoppedValue X τ :=
    ae_of_all _ fun ω => show (0 : ℝ) ≤ X _ ω from hnn _ ω
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hpos hint a
  have hreal : μ.real {ω | a ≤ stoppedValue X τ ω} ≤ 1 / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact hmarkov.trans hstop
  calc μ {ω | ∃ n ≤ N, a ≤ X n ω} ≤ μ {ω | a ≤ stoppedValue X τ ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | a ≤ stoppedValue X τ ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (1 / a) := ENNReal.ofReal_le_ofReal hreal

end Savi.Theory

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Ville's inequality: a nonnegative supermartingale starting at one reaches
the level `a > 0` at some time with probability at most `1 / a`. The event is
the union over horizons `N` of the crossings at or before `N`, each of
probability at most `1 / a` (`Theory.measure_crossing_within_le`), and the
union is monotone. -/
theorem ville {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X F μ) (h0 : ∀ ω, X 0 ω = 1)
    (hnn : ∀ n ω, 0 ≤ X n ω) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ n, a ≤ X n ω} ≤ ENNReal.ofReal (1 / a) := by
  have hunion : {ω | ∃ n, a ≤ X n ω} = ⋃ N, {ω | ∃ n ≤ N, a ≤ X n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  have hmono : Monotone fun N => {ω | ∃ n ≤ N, a ≤ X n ω} := by
    intro M N hMN ω ⟨n, hn, h⟩
    exact ⟨n, hn.trans hMN, h⟩
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun N => Theory.measure_crossing_within_le hX h0 hnn ha N

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Over a nonempty list of components, stakes or stake rules, the mean of
component processes that all start at one starts at one. -/
theorem mixture_zero {ι : Type*} {components : List ι} (hne : components ≠ [])
    {W : ι → ℕ → Ω → ℝ} (h0 : ∀ i ∈ components, ∀ ω, W i 0 ω = 1) (ω : Ω) :
    mixture components W 0 ω = 1 := by
  unfold mixture
  rw [List.map_congr_left fun i hi => h0 i hi ω]
  have hlen : (components.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'
  simp [List.map_const', List.sum_replicate, hlen]

/-- The mean of nonnegative component processes is nonnegative. -/
theorem mixture_nonneg {ι : Type*} {components : List ι} {W : ι → ℕ → Ω → ℝ}
    (hnn : ∀ i ∈ components, ∀ n ω, 0 ≤ W i n ω) (n : ℕ) (ω : Ω) :
    0 ≤ mixture components W n ω := by
  unfold mixture
  refine div_nonneg (List.sum_nonneg fun x hx => ?_) (Nat.cast_nonneg _)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hnn i hi n ω

/-- Ville's inequality for the mean over a nonempty list of components, stakes
or stake rules, of component processes each starting at one and nonnegative,
when the mean is a supermartingale: the mean reaches the level `a > 0` at
some time with probability at most `1 / a`. -/
theorem mixture_crossing_le {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    {ι : Type*} {components : List ι} (hne : components ≠ []) {W : ι → ℕ → Ω → ℝ}
    (h : Supermartingale (mixture components W) F μ)
    (h0 : ∀ i ∈ components, ∀ ω, W i 0 ω = 1)
    (hnn : ∀ i ∈ components, ∀ n ω, 0 ≤ W i n ω) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ n, a ≤ mixture components W n ω} ≤ ENNReal.ofReal (1 / a) :=
  ville h (mixture_zero hne h0) (mixture_nonneg hnn) ha

end Savi.Theory
