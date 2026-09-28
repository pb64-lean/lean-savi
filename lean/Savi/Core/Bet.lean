import Savi.Core.Basic
import Savi.Core.Rat

/-!
# Bets on bounded scores

Clipping, the betting e-factor, the inverse-propensity-weighted score, and
the e-factor of one admitted unit under each design.
-/

namespace Savi

/-- The score clipped to `[-bound, bound]`. -/
def clip (bound x : Rat) : Rat := max (-bound) (min bound x)

/-- The betting e-factor for one unit at stake fraction `stake ∈ [0, 1]`:
one plus the stake times the excess of the clipped score over the margin,
scaled by `bound + margin`, the largest loss the clipped score can show
against the margin. Nonnegative whenever `0 ≤ margin < bound`. -/
def betFactor (bound margin stake d : Rat) : Rat :=
  1 + stake * (clip bound d - margin) / (bound + margin)

/-- The inverse-propensity-weighted clipped score of the observed arm, where
`p` is the recorded propensity of the candidate arm. Positive favours the
candidate: the candidate arm's clipped score is divided by `p`, and the
negated baseline arm's clipped score by `1 - p`. -/
def ipwScore (bound : Rat) (arm : Arm) (p d : Rat) : Rat :=
  match arm with
  | .candidate => clip bound d / p
  | .baseline => -(clip bound d) / (1 - p)

/-- The e-factor of one admitted unit under each design. A direct input is
the host's e-factor. Scored and paired inputs are bet on against `bound`.
An assigned input is bet on through its inverse-propensity-weighted score
against that score's range, `bound / min p (1 - p)`, which is a function of
the recorded propensity. -/
def efactor (bound margin stake : Rat) : Input → Rat
  | .direct e => e
  | .scored d => betFactor bound margin stake d
  | .paired d => betFactor bound margin stake d
  | .assigned arm p d =>
      betFactor (bound / min p (1 - p)) margin stake (ipwScore bound arm p d)

/-- The clipped score is at least `-bound`. -/
theorem neg_le_clip (bound x : Rat) : -bound ≤ clip bound x := by
  unfold clip
  grind

/-- For a nonnegative bound, the clipped score is at most `bound`. -/
theorem clip_le {bound : Rat} (h : 0 ≤ bound) (x : Rat) : clip bound x ≤ bound := by
  unfold clip
  grind

/-- For a nonnegative bound, the clipped score has magnitude at most `bound`. -/
theorem clip_abs_le {bound : Rat} (h : 0 ≤ bound) (x : Rat) : (clip bound x).abs ≤ bound := by
  have h1 := neg_le_clip bound x
  have h2 := clip_le h x
  unfold Rat.abs
  grind

/-- Clipping leaves a score of magnitude at most `bound` unchanged. -/
theorem clip_eq_of_abs_le {bound x : Rat} (h : x.abs ≤ bound) : clip bound x = x := by
  unfold clip
  unfold Rat.abs at h
  grind

/-- The betting e-factor is nonnegative for every score when
`0 ≤ margin < bound` and the stake fraction lies in `[0, 1]`. -/
theorem betFactor_nonneg {bound margin stake : Rat} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (d : Rat) : 0 ≤ betFactor bound margin stake d := by
  have hb : 0 ≤ bound := by grind
  have hB : 0 < bound + margin := by grind
  have hc := neg_le_clip bound d
  have h1 : stake * (-(bound + margin)) ≤ stake * (clip bound d - margin) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hs.1
  have h2 : 0 ≤ (1 - stake) * (bound + margin) :=
    Rat.mul_nonneg (by grind) (Rat.le_of_lt hB)
  have h3 : (-1) * (bound + margin) ≤ stake * (clip bound d - margin) := by grind
  have h4 := (Savi.Rational.le_div_iff hB).mpr h3
  unfold betFactor
  grind

/-- For a nonnegative bound and a propensity strictly between 0 and 1, the
inverse-propensity-weighted clipped score has magnitude at most
`bound / min p (1 - p)`. -/
theorem ipwScore_abs_le {bound p : Rat} (hb : 0 ≤ bound) (hp : 0 < p ∧ p < 1) (arm : Arm)
    (d : Rat) : (ipwScore bound arm p d).abs ≤ bound / min p (1 - p) := by
  have hm : 0 < min p (1 - p) := by grind
  cases arm with
  | candidate =>
    exact Savi.Rational.abs_div_le (clip_abs_le hb d) hm (by grind)
  | baseline =>
    exact Savi.Rational.abs_div_le (by rw [Rat.abs_neg]; exact clip_abs_le hb d) hm (by grind)

/-- The e-factor of a scored input is nonnegative when `0 ≤ margin < bound`
and the stake fraction lies in `[0, 1]`. -/
theorem efactor_scored_nonneg {bound margin stake : Rat} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (d : Rat) : 0 ≤ efactor bound margin stake (.scored d) :=
  betFactor_nonneg h hs d

/-- The e-factor of a paired input is nonnegative when `0 ≤ margin < bound`
and the stake fraction lies in `[0, 1]`. -/
theorem efactor_paired_nonneg {bound margin stake : Rat} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (d : Rat) : 0 ≤ efactor bound margin stake (.paired d) :=
  betFactor_nonneg h hs d

/-- The e-factor of an assigned input is nonnegative when `0 ≤ margin < bound`,
the stake fraction lies in `[0, 1]`, and the recorded propensity lies strictly
between 0 and 1. -/
theorem efactor_assigned_nonneg {bound margin stake p : Rat} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (hp : 0 < p ∧ p < 1) (arm : Arm) (d : Rat) :
    0 ≤ efactor bound margin stake (.assigned arm p d) := by
  have hm : 0 < min p (1 - p) := by grind
  have hm1 : min p (1 - p) ≤ 1 := by grind
  have hle : bound ≤ bound / min p (1 - p) := by
    rw [Savi.Rational.le_div_iff hm]
    have := Rat.mul_le_mul_of_nonneg_left hm1 (show 0 ≤ bound by grind)
    grind
  exact betFactor_nonneg ⟨h.1, by grind⟩ hs _

/-- The e-factor of any input is nonnegative when `0 ≤ margin < bound`, the
stake fraction lies in `[0, 1]`, a direct input's e-factor is nonnegative,
and an assigned input's recorded propensity lies strictly between 0 and 1. -/
theorem efactor_nonneg {bound margin stake : Rat} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (x : Input) (hdirect : ∀ e, x = .direct e → 0 ≤ e)
    (hassigned : ∀ arm p d, x = .assigned arm p d → 0 < p ∧ p < 1) :
    0 ≤ efactor bound margin stake x := by
  cases x with
  | direct e => exact hdirect e rfl
  | scored d => exact efactor_scored_nonneg h hs d
  | paired d => exact efactor_paired_nonneg h hs d
  | assigned arm p d => exact efactor_assigned_nonneg h hs (hassigned arm p d rfl) arm d

/-- For a nonnegative bound and a propensity strictly between 0 and 1, the
e-factor of an assigned input is the bet on its inverse-propensity-weighted
score against the range `bound / min p (1 - p)`, with the weighted score left
unchanged by the clip to that range. -/
theorem efactor_assigned_eq {bound p : Rat} (hb : 0 ≤ bound) (hp : 0 < p ∧ p < 1)
    (margin stake : Rat) (arm : Arm) (d : Rat) :
    efactor bound margin stake (.assigned arm p d) =
      1 + stake * (ipwScore bound arm p d - margin) / (bound / min p (1 - p) + margin) := by
  show betFactor _ _ _ _ = _
  unfold betFactor
  rw [clip_eq_of_abs_le (ipwScore_abs_le hb hp arm d)]

/-- Three closed identities with bound 1, margin 0, stake 1, propensity 3/4 of
the candidate arm and a clipped score of 1 on either arm, each arm weighted by
its propensity: the propensity-weighted sum of the weighted score is 0, of
the bet `betFactor bound margin stake (ipwScore bound arm p d)` against the
raw bound is 3/2, and of `efactor` is 1. -/
theorem betFactor_ipwScore_counterexample :
    (3 / 4 : Rat) * ipwScore 1 .candidate (3 / 4) 1
        + 1 / 4 * ipwScore 1 .baseline (3 / 4) 1 = 0 ∧
      (3 / 4 : Rat) * betFactor 1 0 1 (ipwScore 1 .candidate (3 / 4) 1)
        + 1 / 4 * betFactor 1 0 1 (ipwScore 1 .baseline (3 / 4) 1) = 3 / 2 ∧
      (3 / 4 : Rat) * efactor 1 0 1 (.assigned .candidate (3 / 4) 1)
        + 1 / 4 * efactor 1 0 1 (.assigned .baseline (3 / 4) 1) = 1 := by
  unfold efactor betFactor ipwScore clip
  grind

end Savi
