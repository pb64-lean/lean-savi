import Savi.Core.Bet

/-!
# Wealth and evidence

The wealth of one stake component over an accepted prefix, and the evidence:
the mean of the component wealths.
-/

namespace Savi

/-- The wealth of one stake component after the accepted prefix `pre`: the
product of the e-factors of its units. -/
def componentWealth (bound margin stake : Rat) (pre : List Input) : Rat :=
  (pre.map (efactor bound margin stake)).prod

/-- The evidence after the accepted prefix `pre`: the mean over the stake
components of their wealth. -/
def evidence (bound margin : Rat) (stakes : List Rat) (pre : List Input) : Rat :=
  (stakes.map (fun stake => componentWealth bound margin stake pre)).sum / stakes.length

/-- The wealth of a component over the empty prefix is one. -/
theorem componentWealth_nil (bound margin stake : Rat) :
    componentWealth bound margin stake [] = 1 := rfl

/-- Admitting one more unit multiplies a component's wealth by the unit's
e-factor. -/
theorem componentWealth_append (bound margin stake : Rat) (pre : List Input) (x : Input) :
    componentWealth bound margin stake (pre ++ [x]) =
      componentWealth bound margin stake pre * efactor bound margin stake x := by
  unfold componentWealth
  induction pre with
  | nil => simp [Rat.mul_one, Rat.one_mul]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.prod_cons]
    rw [ih, Rat.mul_assoc]

/-- A component's wealth is nonnegative when every e-factor of the prefix is. -/
theorem componentWealth_nonneg {bound margin stake : Rat} {pre : List Input}
    (h : ∀ x ∈ pre, 0 ≤ efactor bound margin stake x) :
    0 ≤ componentWealth bound margin stake pre := by
  unfold componentWealth
  induction pre with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    grind
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Rat.mul_nonneg (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Over the empty prefix, the evidence of a nonempty stake grid is one. -/
theorem evidence_nil {bound margin : Rat} {stakes : List Rat} (h : stakes ≠ []) :
    evidence bound margin stakes [] = 1 := by
  unfold evidence
  simp only [componentWealth_nil]
  rw [Savi.Rational.sum_map_one]
  have hlen : (stakes.length : Rat) ≠ 0 := by
    intro h0
    exact h (List.length_eq_zero_iff.mp (Rat.natCast_eq_zero_iff.mp h0))
  rw [Rat.div_def, Rat.mul_inv_cancel _ hlen]

/-- Admitting one more unit multiplies every component's wealth by the unit's
e-factor before the mean is taken. -/
theorem evidence_append (bound margin : Rat) (stakes : List Rat) (pre : List Input) (x : Input) :
    evidence bound margin stakes (pre ++ [x]) =
      (stakes.map (fun stake => componentWealth bound margin stake pre *
        efactor bound margin stake x)).sum / stakes.length := by
  unfold evidence
  simp only [componentWealth_append]

/-- The evidence is nonnegative when every e-factor of the prefix is, at every
stake of the grid. -/
theorem evidence_nonneg {bound margin : Rat} {stakes : List Rat} {pre : List Input}
    (h : ∀ stake ∈ stakes, ∀ x ∈ pre, 0 ≤ efactor bound margin stake x) :
    0 ≤ evidence bound margin stakes pre := by
  unfold evidence
  refine Savi.Rational.div_nonneg ?_ Rat.natCast_nonneg
  induction stakes with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons s t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (componentWealth_nonneg (h s List.mem_cons_self))
      (ih fun s' hs' => h s' (List.mem_cons_of_mem s hs'))

end Savi
