import Savi.Theory.Basic

/-!
# Bet factors are e-factors

Under the score null, the betting e-factor at any predictable stake in
`[0, 1]` satisfies the e-factor null; under the counterfactual null with
exogenous assignment, so does the e-factor of the assigned design, whose bet
is on the inverse-propensity-weighted observed score. Both proofs pull the
predictable coefficient of the bet out of the conditional expectation; the
assigned design first passes through the σ-algebra of the past together with
both arms' scores of the unit, where the propensity is the conditional
probability of the candidate arm.
-/

open MeasureTheory

noncomputable section

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Validity -/

/-- Under a valid specification whose design is not `direct`, the margin lies
in `[0, bound)`. -/
theorem margin_lt_bound {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct) :
    0 ≤ s.margin ∧ s.margin < s.bound := by
  rcases hs.bound with h | h
  · exact absurd h hdesign
  · exact ⟨h.2.1, h.2.2⟩

/-! ### Integrability from a bound -/

/-- The cast to the reals of a measurable rational-valued function whose
magnitude is bounded is integrable. -/
theorem integrable_ratCast_of_bound {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℚ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |(f ω : ℝ)| ≤ C) :
    Integrable (fun ω => (f ω : ℝ)) μ :=
  Integrable.of_bound (measurable_ratCast hf).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-! ### The bet with a predictable coefficient -/

/-- One plus a nonnegative bounded coefficient measurable with respect to `G`
times the excess of an integrable variable over `m` has conditional
expectation given `G` at most one, when the conditional mean given `G` of the
variable is at most `m`. -/
theorem condExp_one_add_mul_sub_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {c X : Ω → ℝ} (hc : StronglyMeasurable[G] c)
    {C : ℝ} (hc0 : ∀ ω, 0 ≤ c ω) (hcC : ∀ ω, c ω ≤ C) (hX : Integrable X μ) {m : ℝ}
    (hXm : μ[X | G] ≤ᵐ[μ] fun _ => m) :
    μ[fun ω => 1 + c ω * (X ω - m) | G] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
  have hXm' : Integrable (fun ω => X ω - m) μ := hX.sub (integrable_const m)
  have hcX : Integrable (fun ω => c ω * (X ω - m)) μ :=
    hXm'.bdd_mul (hc.mono hG).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hcC ω)
  have hsplit : (fun ω => 1 + c ω * (X ω - m)) =
      (fun _ => (1 : ℝ)) + fun ω => c ω * (X ω - m) := rfl
  have h1 := condExp_add (μ := μ) (integrable_const (1 : ℝ)) hcX G
  have h2 : μ[c * fun ω => X ω - m | G] =ᵐ[μ] c * μ[fun ω => X ω - m | G] :=
    condExp_mul_of_stronglyMeasurable_left hc hcX hXm'
  have h3 := condExp_sub (μ := μ) hX (integrable_const m) G
  rw [condExp_const hG] at h1 h3
  rw [hsplit]
  filter_upwards [h1, h2, h3, hXm] with ω h1 h2 h3 hXm
  rw [h1, Pi.add_apply]
  have h2' : μ[fun ω => c ω * (X ω - m) | G] ω = c ω * μ[fun ω => X ω - m | G] ω := h2
  have h3' : μ[fun ω => X ω - m | G] ω = μ[X | G] ω - m := h3
  rw [h2', h3']
  nlinarith [hc0 ω]

/-! ### Magnitude bounds on exact rationals -/

/-- For a nonnegative bound, the clipped score has magnitude at most
`bound`. -/
theorem abs_clip_le {bound : ℚ} (h : 0 ≤ bound) (x : ℚ) : |clip bound x| ≤ bound :=
  abs_le.mpr ⟨neg_le_clip bound x, clip_le h x⟩

/-- A quotient whose numerator has magnitude at most `bound` and whose
denominator is at least the positive `f` has magnitude at most `bound / f`. -/
theorem abs_div_le_of_le {x q bound f : ℚ} (hx : |x| ≤ bound) (hf : 0 < f) (hq : f ≤ q) :
    |x / q| ≤ bound / f := by
  rw [abs_div, abs_of_pos (hf.trans_le hq)]
  exact div_le_div₀ ((abs_nonneg x).trans hx) hx hf hq

/-- For a nonnegative bound and a propensity in `[f, 1 - f]` with `0 < f`,
the inverse-propensity-weighted clipped score has magnitude at most
`bound / f`. -/
theorem abs_ipwScore_le {bound p f : ℚ} (hb : 0 ≤ bound) (hf : 0 < f)
    (hp : f ≤ p ∧ p ≤ 1 - f) (arm : Arm) (d : ℚ) : |ipwScore bound arm p d| ≤ bound / f := by
  cases arm with
  | candidate =>
    show |clip bound d / p| ≤ bound / f
    exact abs_div_le_of_le (abs_clip_le hb d) hf hp.1
  | baseline =>
    show |-(clip bound d) / (1 - p)| ≤ bound / f
    exact abs_div_le_of_le (by rw [abs_neg]; exact abs_clip_le hb d) hf (by linarith [hp.2])

/-- For a nonnegative bound and a propensity strictly between `0` and `1`,
the bound is at most `bound / min p (1 - p)`, the range of the
inverse-propensity-weighted score. -/
theorem bound_le_div_min {bound p : ℚ} (hb : 0 ≤ bound) (hp : 0 < p ∧ p < 1) :
    bound ≤ bound / min p (1 - p) := by
  have hmin : 0 < min p (1 - p) := lt_min hp.1 (by linarith [hp.2])
  rw [le_div_iff₀ hmin]
  exact mul_le_of_le_one_right hb ((min_le_left _ _).trans hp.2.le)

/-- A magnitude bound on a rational carries over to its cast to the reals. -/
theorem abs_ratCast_le {q C : ℚ} (h : |q| ≤ C) : |(q : ℝ)| ≤ (C : ℝ) := by
  rw [← Rat.cast_abs]
  exact Rat.cast_le.mpr h

/-! ### The inverse-propensity-weighted observed score -/

/-- The inverse-propensity-weighted observed score of unit `n`, cast to the
reals, is the candidate arm's clipped score over the propensity times the
indicator of the candidate arm, minus the baseline arm's clipped score over
one minus the propensity times the indicator of the baseline arm. -/
theorem ipwScore_observedScore_eq (bound : ℚ) (A : ℕ → Ω → Arm) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ)
    (p : ℚ) (ω : Ω) :
    (ipwScore bound (A n ω) p (observedScore A Yc Yb n ω) : ℝ) =
      ((clip bound (Yc n ω) / p : ℚ) : ℝ) * candidateIndicator A n ω -
        ((clip bound (Yb n ω) / (1 - p) : ℚ) : ℝ) * (1 - candidateIndicator A n ω) := by
  simp only [candidateIndicator, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    observedScore]
  cases h : A n ω with
  | candidate => simp [ipwScore]
  | baseline =>
    simp [ipwScore]
    ring

/-- Under exogenous assignment with propensities in `[f, 1 - f]` for a
positive `f`, and both arms' scores of every unit measurable at the unit's
admission, the conditional mean given the past of the
inverse-propensity-weighted observed score of unit `n + 1` is the
conditional mean given the past of the candidate arm's clipped score minus
the baseline arm's: given the past together with both arms' scores of the
unit, the candidate arm has conditional probability the propensity, which
cancels the weight of either arm. -/
theorem condExp_ipwScore_observedScore {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℕ mΩ} {A : ℕ → Ω → Arm} {P : ℕ → Ω → ℚ} {Yc Yb : ℕ → Ω → ℚ}
    (hex : AssignmentExogenous μ F A P Yc Yb) {f : ℚ} (hf : 0 < f)
    (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hc : ∀ n, Measurable[F (n + 1)] (Yc (n + 1))) (hb : ∀ n, Measurable[F (n + 1)] (Yb (n + 1)))
    {bound : ℚ} (hbound : 0 ≤ bound) (n : ℕ) :
    μ[fun ω => (ipwScore bound (A (n + 1) ω) (P n ω) (observedScore A Yc Yb (n + 1) ω) : ℝ)
        | F n] =ᵐ[μ]
      μ[fun ω => ((clip bound (Yc (n + 1) ω) - clip bound (Yb (n + 1) ω) : ℚ) : ℝ) | F n] := by
  have hFG : F n ≤ pastAndScores F Yc Yb n := le_pastAndScores F Yc Yb n
  have hG : pastAndScores F Yc Yb n ≤ mΩ := pastAndScores_le (hc n) (hb n)
  have hp : ∀ ω, 0 < P n ω ∧ P n ω < 1 := fun ω =>
    ⟨hf.trans_le (hfloor n ω).1, by linarith [(hfloor n ω).2]⟩
  set G := pastAndScores F Yc Yb n with hGdef
  set I := candidateIndicator A (n + 1) with hIdef
  set Wc : Ω → ℝ := fun ω => ((clip bound (Yc (n + 1) ω) / P n ω : ℚ) : ℝ) with hWcdef
  set Wb : Ω → ℝ := fun ω => ((clip bound (Yb (n + 1) ω) / (1 - P n ω) : ℚ) : ℝ) with hWbdef
  have hI_int : Integrable I μ :=
    (integrable_const (1 : ℝ)).indicator (((hex.arm_measurable n).mono (F.le _) le_rfl)
      (MeasurableSpace.measurableSet_top (s := {Arm.candidate})))
  have hWc : StronglyMeasurable[G] Wc :=
    stronglyMeasurable_ratCast (measurable_comp₂_rat (measurable_candidate_pastAndScores F Yc Yb n)
      ((hex.propensity_measurable n).mono hFG le_rfl) fun y p => clip bound y / p)
  have hWb : StronglyMeasurable[G] Wb :=
    stronglyMeasurable_ratCast (measurable_comp₂_rat (measurable_baseline_pastAndScores F Yc Yb n)
      ((hex.propensity_measurable n).mono hFG le_rfl) fun y p => clip bound y / (1 - p))
  have hWc_bd : ∀ ω, ‖Wc ω‖ ≤ ((bound / f : ℚ) : ℝ) := fun ω => by
    rw [Real.norm_eq_abs]
    exact abs_ratCast_le (abs_div_le_of_le (abs_clip_le hbound _) hf (hfloor n ω).1)
  have hWb_bd : ∀ ω, ‖Wb ω‖ ≤ ((bound / f : ℚ) : ℝ) := fun ω => by
    rw [Real.norm_eq_abs]
    exact abs_ratCast_le
      (abs_div_le_of_le (abs_clip_le hbound _) hf (by linarith [(hfloor n ω).2]))
  have hX : (fun ω =>
      (ipwScore bound (A (n + 1) ω) (P n ω) (observedScore A Yc Yb (n + 1) ω) : ℝ)) =
        Wc * I - Wb * (1 - I) := by
    funext ω
    exact ipwScore_observedScore_eq bound A Yc Yb (n + 1) (P n ω) ω
  have h1I_int : Integrable (1 - I) μ := (integrable_const 1).sub hI_int
  have hWcI_int : Integrable (Wc * I) μ :=
    hI_int.bdd_mul (hWc.mono hG).aestronglyMeasurable (ae_of_all _ hWc_bd)
  have hWb1I_int : Integrable (Wb * (1 - I)) μ :=
    h1I_int.bdd_mul (hWb.mono hG).aestronglyMeasurable (ae_of_all _ hWb_bd)
  have h1 : μ[Wc * I | G] =ᵐ[μ] Wc * μ[I | G] :=
    condExp_stronglyMeasurable_mul_of_bound hG hWc hI_int _ (ae_of_all _ hWc_bd)
  have h2 : μ[Wb * (1 - I) | G] =ᵐ[μ] Wb * μ[1 - I | G] :=
    condExp_stronglyMeasurable_mul_of_bound hG hWb h1I_int _ (ae_of_all _ hWb_bd)
  have h3 : μ[1 - I | G] =ᵐ[μ] 1 - μ[I | G] := by
    have := condExp_sub (μ := μ) (integrable_const (1 : ℝ)) hI_int G
    rwa [condExp_const hG] at this
  have h4 : μ[Wc * I - Wb * (1 - I) | G] =ᵐ[μ] μ[Wc * I | G] - μ[Wb * (1 - I) | G] :=
    condExp_sub hWcI_int hWb1I_int G
  have hex' : μ[I | G] =ᵐ[μ] fun ω => (P n ω : ℝ) := hex.exogenous n
  have hGeq : μ[Wc * I - Wb * (1 - I) | G] =ᵐ[μ]
      fun ω => ((clip bound (Yc (n + 1) ω) - clip bound (Yb (n + 1) ω) : ℚ) : ℝ) := by
    filter_upwards [h1, h2, h3, h4, hex'] with ω h1 h2 h3 h4 hex'
    rw [h4, Pi.sub_apply, h1, h2, Pi.mul_apply, Pi.mul_apply, h3, Pi.sub_apply, Pi.one_apply,
      hex']
    have hp0 : ((P n ω : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (hp ω).1.ne'
    have hp1 : (1 : ℝ) - ((P n ω : ℚ) : ℝ) ≠ 0 := by
      have : ((P n ω : ℚ) : ℝ) < 1 := by exact_mod_cast (hp ω).2
      exact (sub_pos.mpr this).ne'
    simp only [hWcdef, hWbdef]
    push_cast
    rw [div_mul_cancel₀ _ hp0, div_mul_cancel₀ _ hp1]
  rw [hX]
  exact (condExp_condExp_of_le hFG hG).symm.trans (condExp_congr_ae hGeq)

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under a valid specification whose design is not `direct` and the score
null, the betting e-factor sequence at any stake process that is predictable
and lies in `[0, 1]` satisfies the e-factor null: every e-factor is
nonnegative, bounded, measurable at the unit's admission, and has conditional
expectation given the past at most one. The conclusion records that a bound
exists and not its value; `Theory.efactorSeq_le_two` states the bound `2`.
The score null and the predictability of the stakes are modeling
assumptions. -/
theorem betFactor_efactorNull {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {D : ℕ → Ω → ℚ} (hnull : ScoreNull μ F s D)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n, Measurable[F n] (Λ n) ∧ ∀ ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1) :
    EFactorNull μ F (efactorSeq s Λ D) := by
  have hb : 0 ≤ s.margin ∧ s.margin < s.bound := margin_lt_bound hs hdesign
  have hΛ' : ∀ n ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1 := fun n ω => (hΛ n).2 ω
  refine ⟨fun n ω => efactorSeq_nonneg hb hΛ' D (n + 1) ω,
    fun n => ⟨2, fun ω => efactorSeq_le_two hb hΛ' D (n + 1) ω⟩,
    fun n => efactorSeq_stronglyMeasurable s (hΛ n).1 (hnull.measurable n), fun n => ?_⟩
  have hB : (0 : ℝ) < s.bound + s.margin := by
    have : (0 : ℚ) < s.bound + s.margin := by linarith [hb.1, hb.2]
    exact_mod_cast this
  have heq : efactorSeq s Λ D (n + 1) = fun ω =>
      1 + ((Λ n ω : ℝ) / (s.bound + s.margin)) *
        (((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) - s.margin) := by
    funext ω
    simp only [efactorSeq, Nat.add_sub_cancel, betFactor_cast]
    ring
  rw [heq]
  refine condExp_one_add_mul_sub_le (F.le n) (C := 1 / ((s.bound : ℝ) + s.margin))
    ((measurable_ratCast (hΛ n).1).div_const _).stronglyMeasurable
    (fun ω => div_nonneg (by exact_mod_cast (hΛ' n ω).1) hB.le)
    (fun ω => div_le_div_of_nonneg_right (by exact_mod_cast (hΛ' n ω).2) hB.le) ?_ (hnull.null n)
  exact integrable_ratCast_of_bound
    ((measurable_comp_rat (hnull.measurable n) (clip s.bound)).mono (F.le _) le_rfl)
    (fun ω => abs_clip_cast_le (by linarith [hb.1, hb.2]) _)

/-- The inverse-propensity-weighted clipped score has conditional mean at most
the margin given the observed past. Mathlib sets `condExp` to zero for a
nonintegrable score, so this bound alone can hold vacuously. In
`ipw_efactorNull_observed`, clipping and the two-sided floor `0 < f ≤ p ≤ 1 - f`
give an integrable weighted score under a finite measure, and the stake bounds
control the e-factor. The anytime bound uses a probability measure. -/
structure ObservedAssignedNull (μ : Measure Ω) (G : Filtration ℕ mΩ) (s : StudySpec)
    (A : ℕ → Ω → Arm) (P Y : ℕ → Ω → ℚ) : Prop where
  propensity_measurable : ∀ n, Measurable[G n] (P n)
  arm_measurable : ∀ n, Measurable[G (n + 1)] (A (n + 1))
  score_measurable : ∀ n, Measurable[G (n + 1)] (Y (n + 1))
  null : ∀ n, μ[fun ω => (ipwScore s.bound (A (n + 1) ω) (P n ω) (Y (n + 1) ω) : ℝ)
    | G n] ≤ᵐ[μ] fun _ => (s.margin : ℝ)

/-- Equal clipped outcomes satisfy the counterfactual null at any nonnegative margin. -/
theorem CounterfactualNull.of_sharpNull {μ : Measure Ω} {F : Filtration ℕ mΩ}
    {s : StudySpec} {Yc Yb : ℕ → Ω → ℚ} (hm : 0 ≤ s.margin)
    (hc : ∀ n, Measurable[F (n + 1)] (Yc (n + 1)))
    (hb : ∀ n, Measurable[F (n + 1)] (Yb (n + 1)))
    (heq : ∀ n ω, clip s.bound (Yc (n + 1) ω) = clip s.bound (Yb (n + 1) ω)) :
    CounterfactualNull μ F s Yc Yb := by
  refine ⟨hc, hb, fun n => ?_⟩
  simp only [heq, sub_self, Rat.cast_zero]
  change μ[(0 : Ω → ℝ) | F n] ≤ᵐ[μ] _
  rw [condExp_zero]
  exact ae_of_all _ fun _ => Rat.cast_nonneg.mpr hm

/-- Predictable stakes give e-factors under the observed assigned null. -/
theorem ipw_efactorNull_observed {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P Y : ℕ → Ω → ℚ}
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : ObservedAssignedNull μ F s A P Y)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n, Measurable[F n] (Λ n) ∧ ∀ ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1) :
    EFactorNull μ F (assignedEfactorSeq s Λ A P Y) := by
  have hb : 0 ≤ s.margin ∧ s.margin < s.bound :=
    margin_lt_bound hs (by rw [hdesign]; exact Design.noConfusion)
  have hb0 : 0 < s.bound := hb.1.trans_lt hb.2
  have hp : ∀ n ω, 0 < P n ω ∧ P n ω < 1 := fun n ω =>
    ⟨hf.trans_le (hfloor n ω).1, by linarith [(hfloor n ω).2]⟩
  have hΛ' : ∀ n ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1 := fun n ω => (hΛ n).2 ω
  refine ⟨fun n ω => ?_, fun n => ⟨2, fun ω => ?_⟩, fun n =>
    assignedEfactorSeq_stronglyMeasurable s (hΛ n).1 (hnull.propensity_measurable n)
      (hnull.arm_measurable n) (hnull.score_measurable n), fun n => ?_⟩
  · simp only [assignedEfactorSeq, Nat.add_sub_cancel]
    exact Rat.cast_nonneg.mpr (efactor_assigned_nonneg hb (hΛ' n ω) (hp n ω) _ _)
  · simp only [assignedEfactorSeq, Nat.add_sub_cancel]
    have : efactor s.bound s.margin (Λ n ω)
        (.assigned (A (n + 1) ω) (P n ω) (Y (n + 1) ω)) ≤ 2 := by
      show betFactor _ _ _ _ ≤ 2
      exact betFactor_le_two ⟨hb.1, hb.2.trans_le (bound_le_div_min hb0.le (hp n ω))⟩
        (hΛ' n ω) _
    exact_mod_cast this
  · have hB : (0 : ℝ) < s.bound + s.margin := by
      have : (0 : ℚ) < s.bound + s.margin := by linarith [hb.1, hb.2]
      exact_mod_cast this
    have hB' : ∀ ω, (s.bound : ℝ) + s.margin ≤
        ((s.bound / min (P n ω) (1 - P n ω) : ℚ) : ℝ) + s.margin := fun ω => by
      have : ((s.bound : ℚ) : ℝ) ≤ ((s.bound / min (P n ω) (1 - P n ω) : ℚ) : ℝ) :=
        Rat.cast_le.mpr (bound_le_div_min hb0.le (hp n ω))
      linarith
    have heq : assignedEfactorSeq s Λ A P Y (n + 1) = fun ω =>
        1 + ((Λ n ω : ℝ) / (((s.bound / min (P n ω) (1 - P n ω) : ℚ) : ℝ) + s.margin)) *
          ((ipwScore s.bound (A (n + 1) ω) (P n ω) (Y (n + 1) ω) : ℝ) -
            s.margin) := by
      funext ω
      simp only [assignedEfactorSeq, Nat.add_sub_cancel]
      rw [efactor_assigned_eq hb0.le (hp n ω)]
      push_cast
      ring
    have hcm : StronglyMeasurable[F n] fun ω =>
        (Λ n ω : ℝ) / (((s.bound / min (P n ω) (1 - P n ω) : ℚ) : ℝ) + s.margin) :=
      (measurable_comp₂_rat (hΛ n).1 (hnull.propensity_measurable n) fun l p =>
        (l : ℝ) / (((s.bound / min p (1 - p) : ℚ) : ℝ) + s.margin)).stronglyMeasurable
    have hX_int : Integrable (fun ω =>
        (ipwScore s.bound (A (n + 1) ω) (P n ω) (Y (n + 1) ω) : ℝ)) μ := by
      refine integrable_ratCast_of_bound (C := ((s.bound / f : ℚ) : ℝ)) ?_ fun ω =>
        abs_ratCast_le (abs_ipwScore_le hb0.le hf (hfloor n ω) _ _)
      exact (Measurable.of_discrete
        (f := fun q : Arm × ℚ × ℚ => ipwScore s.bound q.1 q.2.1 q.2.2)).comp
        (((hnull.arm_measurable n).mono (F.le _) le_rfl).prodMk
          (((hnull.propensity_measurable n).mono (F.le _) le_rfl).prodMk
            ((hnull.score_measurable n).mono (F.le _) le_rfl)))
    rw [heq]
    exact condExp_one_add_mul_sub_le (F.le n) (C := 1 / ((s.bound : ℝ) + s.margin)) hcm
      (fun ω => div_nonneg (by exact_mod_cast (hΛ' n ω).1) (hB.le.trans (hB' ω)))
      (fun ω => div_le_div₀ zero_le_one (by exact_mod_cast (hΛ' n ω).2) hB (hB' ω))
      hX_int (hnull.null n)

/-- Exogenous assignment gives e-factors under the counterfactual null at predictable stakes. -/
theorem ipw_efactorNull {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {s : StudySpec} (hs : s.Valid) (hdesign : s.design = .assigned)
    {A : ℕ → Ω → Arm} {P : ℕ → Ω → ℚ} {Yc Yb : ℕ → Ω → ℚ}
    (hex : AssignmentExogenous μ F A P Yc Yb)
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ n ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hnull : CounterfactualNull μ F s Yc Yb)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n, Measurable[F n] (Λ n) ∧ ∀ ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1) :
    EFactorNull μ F (assignedEfactorSeq s Λ A P (observedScore A Yc Yb)) := by
  have hb := margin_lt_bound hs (by rw [hdesign]; exact Design.noConfusion)
  refine ipw_efactorNull_observed hs hdesign hf hfloor
    ⟨hex.propensity_measurable, hex.arm_measurable, fun n => ?_, fun n => ?_⟩ hΛ
  · exact observedScore_measurable (hex.arm_measurable n) (hnull.candidate_measurable n)
      (hnull.baseline_measurable n)
  · exact (condExp_ipwScore_observedScore hex hf hfloor hnull.candidate_measurable
      hnull.baseline_measurable (hb.1.trans hb.2.le) n).trans_le (hnull.null n)

end Savi

end
