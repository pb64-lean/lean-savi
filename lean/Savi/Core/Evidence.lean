import Savi.Core.Bet

/-!
# Wealth and evidence

The wealth of one stake component over an accepted prefix, and the evidence:
the mean of the component wealths. Each is stated twice: at a constant stake
per component, and under a stake rule per component, the stake of a step
being the rule applied to the accepted prefix before the step. The constant
grid is the special case whose rules are constant.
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

/-- The wealth of one stake component after the accepted prefix `pre` under
a stake rule: the product over the steps of `pre` of the e-factor of the unit
admitted at that step, at the stake the rule gives the step, which is the
rule applied to the accepted prefix before the step. -/
def componentWealthWith (bound margin : Rat) (rule : List Input → Rat) (pre : List Input) : Rat :=
  go [] pre
where
  /-- The product over the units `rest`, admitted after the accepted prefix
  `seen`, of the e-factor of each at the rule's stake for the accepted prefix
  before it. -/
  go (seen : List Input) : List Input → Rat
    | [] => 1
    | x :: rest => efactor bound margin (rule seen) x * go (seen ++ [x]) rest

/-- The evidence after the accepted prefix `pre` under a stake rule per
component: the mean over the components of their wealth under their rules. -/
def evidenceWith (bound margin : Rat) (rules : List (List Input → Rat)) (pre : List Input) : Rat :=
  (rules.map fun rule => componentWealthWith bound margin rule pre).sum / rules.length

/-- The wealth of a component under a stake rule over the empty prefix is
one. -/
theorem componentWealthWith_nil (bound margin : Rat) (rule : List Input → Rat) :
    componentWealthWith bound margin rule [] = 1 := rfl

/-- Over `pre ++ [x]`, the product from the accepted prefix `seen` is the
product from `seen` over `pre` times the e-factor of `x` at the rule's stake
for `seen ++ pre`. -/
private theorem componentWealthWith_go_append (bound margin : Rat) (rule : List Input → Rat)
    (seen pre : List Input) (x : Input) :
    componentWealthWith.go bound margin rule seen (pre ++ [x]) =
      componentWealthWith.go bound margin rule seen pre *
        efactor bound margin (rule (seen ++ pre)) x := by
  induction pre generalizing seen with
  | nil => simp [componentWealthWith.go, Rat.mul_one, Rat.one_mul]
  | cons a t ih =>
    simp only [List.cons_append, componentWealthWith.go]
    rw [ih, Rat.mul_assoc, List.append_assoc, List.singleton_append]

/-- Admitting one more unit multiplies a component's wealth under a stake rule
by the unit's e-factor at the rule's stake for the accepted prefix before
it. -/
theorem componentWealthWith_append (bound margin : Rat) (rule : List Input → Rat)
    (pre : List Input) (x : Input) :
    componentWealthWith bound margin rule (pre ++ [x]) =
      componentWealthWith bound margin rule pre * efactor bound margin (rule pre) x := by
  unfold componentWealthWith
  rw [componentWealthWith_go_append, List.nil_append]

/-- Under a constant rule, the product from any accepted prefix over `pre` is
the wealth of the constant stake over `pre`. -/
private theorem componentWealthWith_go_const (bound margin stake : Rat) (seen pre : List Input) :
    componentWealthWith.go bound margin (fun _ => stake) seen pre =
      componentWealth bound margin stake pre := by
  induction pre generalizing seen with
  | nil => rfl
  | cons a t ih =>
    rw [componentWealthWith.go, ih]
    simp only [componentWealth, List.map_cons, List.prod_cons]

/-- A component's wealth under a constant rule is its wealth at that constant
stake. -/
theorem componentWealthWith_const (bound margin stake : Rat) (pre : List Input) :
    componentWealthWith bound margin (fun _ => stake) pre = componentWealth bound margin stake pre :=
  componentWealthWith_go_const bound margin stake [] pre

/-- Under a stake rule whose stakes on the prefixes of `pre` lie in `[0, 1]`,
a component's wealth over `pre` is nonnegative when `0 ≤ margin < bound`,
every direct input's e-factor in `pre` is nonnegative, and every assigned
input's recorded propensity in `pre` lies strictly between 0 and 1: the
product from any accepted prefix `seen` over the rest of `pre` is. -/
private theorem componentWealthWith_go_nonneg {bound margin : Rat} {rule : List Input → Rat}
    {pre : List Input} (h : 0 ≤ margin ∧ margin < bound)
    (hrule : ∀ q, q <+: pre → 0 ≤ rule q ∧ rule q ≤ 1)
    (hdirect : ∀ x ∈ pre, ∀ e, x = .direct e → 0 ≤ e)
    (hassigned : ∀ x ∈ pre, ∀ arm p d, x = .assigned arm p d → 0 < p ∧ p < 1)
    (seen rest : List Input) (hsplit : seen ++ rest = pre) :
    0 ≤ componentWealthWith.go bound margin rule seen rest := by
  induction rest generalizing seen with
  | nil =>
    simp only [componentWealthWith.go]
    decide
  | cons x t ih =>
    simp only [componentWealthWith.go]
    have hx : x ∈ pre := hsplit ▸ List.mem_append_right seen List.mem_cons_self
    have hseen : seen <+: pre := ⟨x :: t, hsplit⟩
    refine Rat.mul_nonneg ?_ (ih (seen ++ [x]) (by rw [List.append_assoc, List.singleton_append, hsplit]))
    exact efactor_nonneg h (hrule seen hseen) x (hdirect x hx) (hassigned x hx)

/-- Under a stake rule whose stakes on the prefixes of `pre` lie in `[0, 1]`,
a component's wealth over `pre` is nonnegative when `0 ≤ margin < bound`,
every direct input's e-factor in `pre` is nonnegative, and every assigned
input's recorded propensity in `pre` lies strictly between 0 and 1. -/
theorem componentWealthWith_nonneg {bound margin : Rat} {rule : List Input → Rat}
    {pre : List Input} (h : 0 ≤ margin ∧ margin < bound)
    (hrule : ∀ q, q <+: pre → 0 ≤ rule q ∧ rule q ≤ 1)
    (hdirect : ∀ x ∈ pre, ∀ e, x = .direct e → 0 ≤ e)
    (hassigned : ∀ x ∈ pre, ∀ arm p d, x = .assigned arm p d → 0 < p ∧ p < 1) :
    0 ≤ componentWealthWith bound margin rule pre :=
  componentWealthWith_go_nonneg h hrule hdirect hassigned [] pre rfl

/-- Over the empty prefix, the evidence under a nonempty list of stake rules
is one. -/
theorem evidenceWith_nil {bound margin : Rat} {rules : List (List Input → Rat)} (h : rules ≠ []) :
    evidenceWith bound margin rules [] = 1 := by
  unfold evidenceWith
  simp only [componentWealthWith_nil]
  rw [Savi.Rational.sum_map_one]
  have hlen : (rules.length : Rat) ≠ 0 := by
    intro h0
    exact h (List.length_eq_zero_iff.mp (Rat.natCast_eq_zero_iff.mp h0))
  rw [Rat.div_def, Rat.mul_inv_cancel _ hlen]

/-- The evidence under the constant rules of a stake grid is the evidence over
the grid. -/
theorem evidenceWith_const (bound margin : Rat) (stakes : List Rat) (pre : List Input) :
    evidenceWith bound margin (stakes.map fun stake => fun _ => stake) pre =
      evidence bound margin stakes pre := by
  unfold evidenceWith evidence
  simp only [List.map_map, List.length_map, Function.comp_def, componentWealthWith_const]

/-- Admitting one more unit multiplies every component's wealth under its
stake rule by the unit's e-factor at the rule's stake for the accepted prefix
before it, before the mean is taken. -/
theorem evidenceWith_append (bound margin : Rat) (rules : List (List Input → Rat))
    (pre : List Input) (x : Input) :
    evidenceWith bound margin rules (pre ++ [x]) =
      (rules.map fun rule => componentWealthWith bound margin rule pre *
        efactor bound margin (rule pre) x).sum / rules.length := by
  unfold evidenceWith
  simp only [componentWealthWith_append]

/-- Under stake rules whose stakes on the prefixes of `pre` lie in `[0, 1]`,
the evidence over `pre` is nonnegative when `0 ≤ margin < bound`, every direct
input's e-factor in `pre` is nonnegative, and every assigned input's recorded
propensity in `pre` lies strictly between 0 and 1. -/
theorem evidenceWith_nonneg {bound margin : Rat} {rules : List (List Input → Rat)}
    {pre : List Input} (h : 0 ≤ margin ∧ margin < bound)
    (hrules : ∀ rule ∈ rules, ∀ q, q <+: pre → 0 ≤ rule q ∧ rule q ≤ 1)
    (hdirect : ∀ x ∈ pre, ∀ e, x = .direct e → 0 ≤ e)
    (hassigned : ∀ x ∈ pre, ∀ arm p d, x = .assigned arm p d → 0 < p ∧ p < 1) :
    0 ≤ evidenceWith bound margin rules pre := by
  unfold evidenceWith
  refine Savi.Rational.div_nonneg ?_ Rat.natCast_nonneg
  induction rules with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Rat.le_refl
  | cons r t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg
      (componentWealthWith_nonneg h (hrules r List.mem_cons_self) hdirect hassigned)
      (ih fun r' hr' => hrules r' (List.mem_cons_of_mem r hr'))

end Savi
