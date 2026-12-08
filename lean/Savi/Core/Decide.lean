import Savi.Core.Basic

/-!
# Decisions

The decision function over the registered minimum and maximum prefix
lengths, the rejection threshold, the evidence and the verdicts on the
registered conditions.
-/

namespace Savi

/-- The decision after `n` admissions with evidence `e` and verdicts `v`:
`rejectNull` when `n` has reached the registered minimum, `e` reaches
`1 / alpha` and every verdict holds; `vetoed` with the failing names when `n`
has reached the registered minimum and `e` reaches `1 / alpha` but a verdict
fails; otherwise `exhausted` when `n` has reached the registered maximum, and
`continue` when it has not. The rejection test precedes the exhaustion test,
so `rejectNull` and `vetoed` arise at every prefix length at or above the
registered minimum, including lengths beyond the registered maximum. The
threshold `1 / alpha` is the toolchain's total division, which is `0` when
`alpha` is `0`; a positive `alpha` is a condition of the study
specification's validity, not of this function. -/
protected def decide (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat) (e : Rat)
    (v : List Verdict) : Decision :=
  if minAdmitted ≤ n ∧ 1 / alpha ≤ e then
    match v.filter (fun x => !x.holds) with
    | [] => .rejectNull
    | failing => .vetoed (failing.map Verdict.name)
  else if maxAdmitted ≤ n then .exhausted
  else .continue

/-- The decision is `rejectNull` exactly when the prefix length has reached
the registered minimum, the evidence reaches `1 / alpha`, and every verdict
holds. -/
theorem decide_rejectNull_iff (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat) (e : Rat)
    (v : List Verdict) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .rejectNull ↔
      (minAdmitted ≤ n ∧ 1 / alpha ≤ e) ∧ ∀ x ∈ v, x.holds = true := by
  unfold Savi.decide
  by_cases hwin : minAdmitted ≤ n ∧ 1 / alpha ≤ e
  · rw [ite_eq_left hwin]
    cases hf : v.filter (fun x => !x.holds) with
    | nil =>
      rw [List.filter_eq_nil_iff] at hf
      constructor
      · intro _
        exact ⟨hwin, fun x hx => by simpa using hf x hx⟩
      · intro _
        rfl
    | cons y ys =>
      have hy : y ∈ v.filter (fun x => !x.holds) := by
        rw [hf]
        exact List.mem_cons_self
      rw [List.mem_filter] at hy
      constructor
      · intro habs
        exact absurd habs (by simp)
      · intro ⟨_, hall⟩
        have := hall y hy.1
        simp [this] at hy
  · rw [ite_eq_right hwin]
    constructor
    · intro habs
      split at habs <;> exact absurd habs (by simp)
    · intro ⟨hw, _⟩
      exact absurd hw hwin

/-- Rejecting the null requires every verdict to hold. -/
theorem rejectNull_implies_verdicts (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat)
    (e : Rat) (v : List Verdict) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .rejectNull → ∀ x ∈ v, x.holds = true :=
  fun h => ((decide_rejectNull_iff minAdmitted maxAdmitted alpha n e v).mp h).2

/-- Rejecting the null requires the prefix length to have reached the
registered minimum and the evidence to reach `1 / alpha`. -/
theorem rejectNull_implies_window (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat)
    (e : Rat) (v : List Verdict) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .rejectNull →
      minAdmitted ≤ n ∧ 1 / alpha ≤ e :=
  fun h => ((decide_rejectNull_iff minAdmitted maxAdmitted alpha n e v).mp h).1

/-- The decision is `exhausted` exactly when it is not the case that the
prefix length has reached the registered minimum with the evidence reaching
`1 / alpha`, and the prefix length has reached the registered maximum. -/
theorem decide_exhausted_iff (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat) (e : Rat)
    (v : List Verdict) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .exhausted ↔
      ¬ (minAdmitted ≤ n ∧ 1 / alpha ≤ e) ∧ maxAdmitted ≤ n := by
  unfold Savi.decide
  by_cases hwin : minAdmitted ≤ n ∧ 1 / alpha ≤ e
  · rw [ite_eq_left hwin]
    cases hf : v.filter (fun x => !x.holds) <;> simp [hwin]
  · rw [ite_eq_right hwin]
    by_cases hmax : maxAdmitted ≤ n
    · rw [ite_eq_left hmax]
      simp [hwin, hmax]
    · rw [ite_eq_right hmax]
      simp [hwin, hmax]

/-- The decision is `continue` exactly when it is not the case that the
prefix length has reached the registered minimum with the evidence reaching
`1 / alpha`, and the prefix length is below the registered maximum. -/
theorem decide_continue_iff (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat) (e : Rat)
    (v : List Verdict) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .continue ↔
      ¬ (minAdmitted ≤ n ∧ 1 / alpha ≤ e) ∧ n < maxAdmitted := by
  unfold Savi.decide
  by_cases hwin : minAdmitted ≤ n ∧ 1 / alpha ≤ e
  · rw [ite_eq_left hwin]
    cases hf : v.filter (fun x => !x.holds) <;> simp [hwin]
  · rw [ite_eq_right hwin]
    by_cases hmax : maxAdmitted ≤ n
    · rw [ite_eq_left hmax]
      simp [hwin, hmax]
    · rw [ite_eq_right hmax]
      simp [hwin, Nat.lt_of_not_le hmax]

/-- The decision is `vetoed failing` exactly when the prefix length has
reached the registered minimum, the evidence reaches `1 / alpha`, and `failing`
is the nonempty list of the names of the verdicts that do not hold, in order. -/
theorem decide_vetoed_iff (minAdmitted maxAdmitted : Nat) (alpha : Rat) (n : Nat) (e : Rat)
    (v : List Verdict) (failing : List String) :
    Savi.decide minAdmitted maxAdmitted alpha n e v = .vetoed failing ↔
      (minAdmitted ≤ n ∧ 1 / alpha ≤ e) ∧ failing ≠ [] ∧
        failing = (v.filter (fun x => !x.holds)).map Verdict.name := by
  unfold Savi.decide
  by_cases hwin : minAdmitted ≤ n ∧ 1 / alpha ≤ e
  · rw [ite_eq_left hwin]
    cases hf : v.filter (fun x => !x.holds) with
    | nil => simp [hwin]
    | cons y ys =>
      simp only [hwin, true_and, List.map_cons]
      constructor
      · intro h
        have := Decision.vetoed.inj h
        exact ⟨by rw [← this]; simp, this.symm⟩
      · intro ⟨_, h⟩
        rw [h]
  · rw [ite_eq_right hwin]
    split <;> simp [hwin]

end Savi
