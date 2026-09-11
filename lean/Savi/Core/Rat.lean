/-!
# Arithmetic on exact rationals

Facts about order, division and sums on exact rationals that the core proofs
use. They are stated here, in a namespace of their own, so that Core imports
nothing outside the toolchain. Nothing here mentions a concept of the
library.
-/

namespace Savi.Rational

/-- The inverse of a nonnegative rational is nonnegative. -/
theorem inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))

/-- The quotient of two nonnegative rationals is nonnegative. -/
theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (inv_nonneg hb)

/-- For a positive divisor `c`, `a ≤ b / c` exactly when `a * c ≤ b`. -/
theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := Rat.ne_of_gt hc
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel hne] at this
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at this

/-- For a positive divisor `c`, `a / c ≤ b` exactly when `a ≤ b * c`. -/
theorem div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := Rat.ne_of_gt hc
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel hne] at this
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at this

/-- A nonnegative numerator over a larger positive denominator is not larger. -/
theorem div_le_div_of_le_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [div_le_iff hc]
  have h1 : a / b * b ≤ a / b * c :=
    Rat.mul_le_mul_of_nonneg_left hbc (div_nonneg ha (Rat.le_of_lt hb))
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1

/-- A quotient whose numerator has magnitude at most `bound` and whose
denominator is at least the positive `m` has magnitude at most `bound / m`. -/
theorem abs_div_le {bound c m q : Rat} (hc : c.abs ≤ bound) (hm : 0 < m) (hmq : m ≤ q) :
    (c / q).abs ≤ bound / m := by
  have hb : 0 ≤ bound := Rat.le_trans Rat.abs_nonneg hc
  have hq : 0 < q := by grind
  have hnn : 0 ≤ bound / m := div_nonneg hb (Rat.le_of_lt hm)
  have hmul : bound / m * m ≤ bound / m * q := Rat.mul_le_mul_of_nonneg_left hmq hnn
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hm)] at hmul
  unfold Rat.abs at hc
  have hupper : c / q ≤ bound / m := by
    rw [div_le_iff hq]
    grind
  have hlower : -(bound / m) ≤ c / q := by
    rw [le_div_iff hq]
    grind
  unfold Rat.abs
  grind

/-- The sum of a list of ones, one per element of a list, is the length of
the list. -/
theorem sum_map_one {α : Type} (l : List α) : (l.map fun _ => (1 : Rat)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [ih]
    grind

end Savi.Rational
