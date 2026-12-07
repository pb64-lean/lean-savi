import Savi.Core.Bet
import Savi.Core.Evidence
import Savi.Core.Decide
import Savi.Spec.Study

/-!
# Evaluation under a study specification

The e-factor, component wealth, evidence and decision of the core
mathematics read through a study specification, with the specification's
statements restated on them, and the component wealth and evidence under
stake rules, of which the constant grid is the special case.
-/

namespace Savi

/-- The e-factor of one admitted unit under the study's bound and margin at
the given stake. -/
def StudySpec.efactor (s : StudySpec) (stake : Rat) : Input → Rat :=
  Savi.efactor s.bound s.margin stake

/-- The wealth of one stake component after the accepted prefix `pre` under
the study's bound and margin. -/
def StudySpec.componentWealth (s : StudySpec) (stake : Rat) (pre : List Input) : Rat :=
  Savi.componentWealth s.bound s.margin stake pre

/-- The evidence after the accepted prefix `pre` under the study's bound and
margin: the mean over the stake components of their wealth. -/
def StudySpec.evidence (s : StudySpec) (stakes : List Rat) (pre : List Input) : Rat :=
  Savi.evidence s.bound s.margin stakes pre

/-- The wealth of one stake component after the accepted prefix `pre` under
the study's bound and margin and a stake rule: the stake of each step is the
rule applied to the accepted prefix before it. -/
def StudySpec.componentWealthWith (s : StudySpec) (rule : List Input → Rat) (pre : List Input) :
    Rat :=
  Savi.componentWealthWith s.bound s.margin rule pre

/-- The evidence after the accepted prefix `pre` under the study's bound and
margin and a stake rule per component: the mean over the components of their
wealth under their rules. A constant grid uses `StakePolicy.rules`
(`evidenceWith_const`). For a predictable policy, each rule returns the
rational value of the `Stake` its host component supplies for the prefix. -/
def StudySpec.evidenceWith (s : StudySpec) (rules : List (List Input → Rat)) (pre : List Input) :
    Rat :=
  Savi.evidenceWith s.bound s.margin rules pre

/-- The decision after `n` admissions with evidence `e` and verdicts `v`
under the study's window and rejection threshold. -/
def StudySpec.decide (s : StudySpec) (n : Nat) (e : Rat) (v : List Verdict) : Decision :=
  Savi.decide s.minAdmitted s.maxAdmitted s.alpha n e v

/-- Admitting one more unit multiplies a component's wealth by the unit's
e-factor. -/
theorem StudySpec.componentWealth_append (s : StudySpec) (stake : Rat) (pre : List Input)
    (x : Input) :
    s.componentWealth stake (pre ++ [x]) = s.componentWealth stake pre * s.efactor stake x :=
  Savi.componentWealth_append s.bound s.margin stake pre x

/-- Admitting one more unit multiplies every component's wealth by the unit's
e-factor before the mean is taken. -/
theorem StudySpec.evidence_append (s : StudySpec) (stakes : List Rat) (pre : List Input)
    (x : Input) :
    s.evidence stakes (pre ++ [x]) =
      (stakes.map fun stake => s.componentWealth stake pre * s.efactor stake x).sum /
        stakes.length :=
  Savi.evidence_append s.bound s.margin stakes pre x

/-- Admitting one more unit multiplies a component's wealth under a stake rule
by the unit's e-factor at the rule's stake for the accepted prefix before
it. -/
theorem StudySpec.componentWealthWith_append (s : StudySpec) (rule : List Input → Rat)
    (pre : List Input) (x : Input) :
    s.componentWealthWith rule (pre ++ [x]) =
      s.componentWealthWith rule pre * s.efactor (rule pre) x :=
  Savi.componentWealthWith_append s.bound s.margin rule pre x

/-- The evidence under the rules of the study's stake policy is the evidence
over its components: for a constant grid, the evaluation under its constant
rules is the evaluation over the grid, and for a predictable policy both
lists are empty. -/
theorem StudySpec.evidenceWith_const (s : StudySpec) (pre : List Input) :
    s.evidenceWith s.stakes.rules pre = s.evidence s.stakes.components pre :=
  Savi.evidenceWith_const s.bound s.margin s.stakes.components pre

/-- Admitting one more unit multiplies every component's wealth under its
stake rule by the unit's e-factor at the rule's stake for the accepted prefix
before it, before the mean is taken. -/
theorem StudySpec.evidenceWith_append (s : StudySpec) (rules : List (List Input → Rat))
    (pre : List Input) (x : Input) :
    s.evidenceWith rules (pre ++ [x]) =
      (rules.map fun rule => s.componentWealthWith rule pre * s.efactor (rule pre) x).sum /
        rules.length :=
  Savi.evidenceWith_append s.bound s.margin rules pre x

/-- Rejecting the null requires every verdict to hold. -/
theorem StudySpec.rejectNull_implies_verdicts (s : StudySpec) (n : Nat) (e : Rat)
    (v : List Verdict) : s.decide n e v = .rejectNull → ∀ x ∈ v, x.holds = true :=
  Savi.rejectNull_implies_verdicts s.minAdmitted s.maxAdmitted s.alpha n e v

/-- Rejecting the null requires the prefix length to have reached the
registered minimum and the evidence to reach `1 / alpha`. -/
theorem StudySpec.rejectNull_implies_window (s : StudySpec) (n : Nat) (e : Rat)
    (v : List Verdict) : s.decide n e v = .rejectNull → s.minAdmitted ≤ n ∧ 1 / s.alpha ≤ e :=
  Savi.rejectNull_implies_window s.minAdmitted s.maxAdmitted s.alpha n e v

/-- The decision is `exhausted` exactly when it is not the case that the
prefix length has reached the registered minimum with the evidence reaching
`1 / alpha`, and the prefix length has reached the registered maximum. -/
theorem StudySpec.decide_exhausted_iff (s : StudySpec) (n : Nat) (e : Rat) (v : List Verdict) :
    s.decide n e v = .exhausted ↔ ¬ (s.minAdmitted ≤ n ∧ 1 / s.alpha ≤ e) ∧ s.maxAdmitted ≤ n :=
  Savi.decide_exhausted_iff s.minAdmitted s.maxAdmitted s.alpha n e v

/-- Under a valid specification whose design is not `direct`, the e-factor of
any input is nonnegative when the stake lies in `[0, 1]`, a direct input's
e-factor is nonnegative, and an assigned input's recorded propensity lies
strictly between 0 and 1. -/
theorem StudySpec.efactor_nonneg {s : StudySpec} (hs : s.Valid) (hdesign : s.design ≠ .direct)
    {stake : Rat} (hstake : 0 ≤ stake ∧ stake ≤ 1) (x : Input)
    (hdirect : ∀ e, x = .direct e → 0 ≤ e)
    (hassigned : ∀ arm p d, x = .assigned arm p d → 0 < p ∧ p < 1) :
    0 ≤ s.efactor stake x := by
  have hbound : 0 ≤ s.margin ∧ s.margin < s.bound := by
    rcases hs.bound with h | h
    · exact absurd h hdesign
    · exact ⟨h.2.1, h.2.2⟩
  exact Savi.efactor_nonneg hbound hstake x hdirect hassigned

end Savi
