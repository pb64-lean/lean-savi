# Deviations from the specification

Every statement of the specification that could not be stated or proved as
written is kept under its name in the nearest provable form. This file records
each such change and its reason. Entries are grouped by phase and name the
declaration they concern.

## Phase 0: scaffold

No statement of the specification is involved in this phase.

## Phase 1: core

Throughout Core the specification's binder `λ` is written `stake` and `λs`
is written `stakes`, because `λ` is a reserved token in Lean 4. This changes
no statement and is not repeated below.

- `ipwScore`: the specification applies `ipwScore s.bound arm p d` in
  `efactor` and `ipw_efactorNull` but does not define it. The library defines
  it as `clip bound d / p` for the candidate arm and `-(clip bound d) / (1 - p)`
  for the baseline arm, `p` being the recorded propensity of the candidate
  arm. Positive favours the candidate, as for `pairedScore`, and over the arm
  draw its mean is the candidate arm's clipped score minus the baseline
  arm's.
- `efactor`: the specification writes `efactor (s : StudySpec) (λ : ℚ)` and
  reads `s.bound` and `s.margin`. In Core the signature is
  `efactor (bound margin stake : ℚ)`, taking those two numbers explicitly,
  because `StudySpec` is defined in the Spec layer, which imports Core.
- `efactor` (assigned design): the specification bets against `bound`, as
  `betFactor s.bound s.margin λ (ipwScore s.bound arm p d)`. Core bets against
  `bound / min p (1 - p)`, the range of the inverse-propensity-weighted score
  (`ipwScore_abs_le`), so that the weighted score enters the bet unclipped
  (`efactor_assigned_eq`). Against `bound` alone, `betFactor` clips the
  weighted score back to `[-bound, bound]`, which removes the weighting that
  makes its mean over the arm draw equal the difference of the arms' clipped
  scores. The specification names `CounterfactualNull` without defining it;
  this entry reads it as: the conditional mean, given the past, of the
  candidate arm's clipped score minus the baseline arm's clipped score is at
  most the margin. Under that reading the specification's form is not an
  e-factor: `betFactor_ipwScore_counterexample` exhibits an instance with
  both clipped scores equal, so the difference is 0, at the margin 0, in which
  the weighted score has mean 0 over the arm draw while the specification's
  form has mean 3/2 and Core's form has mean 1. The corrected range is a
  function of the recorded propensity, hence predictable, and
  `efactor_assigned_nonneg` holds under it. Fixing the definition of
  `CounterfactualNull`, and checking whether the counterexample refutes the
  specification's form under it, is an obligation on the Theory layer.
- `componentWealth`: takes `bound margin stake` explicitly instead of a
  `StudySpec` and `λ`, for the reason given under `efactor`.
- `evidence`: takes `bound margin` explicitly instead of a `StudySpec`, for
  the reason given under `efactor`.
- `decide`: takes `minAdmitted maxAdmitted alpha` explicitly instead of a
  `StudySpec`, because `StudySpec` is defined in the Spec layer, which
  imports Core. The specification's prose has `rejectNull` arise when the
  evidence reaches `1 / alpha` inside the registered window, while its
  `decide` tests rejection before exhaustion and so rejects at every prefix
  length at or above the registered minimum, including lengths beyond the
  registered maximum; Core follows `decide`, and `rejectNull_implies_window`
  is one-sided as the specification states it.
- `betFactor_nonneg`: the statement is the specification's.
- `componentWealth_append`: stated over the explicit `bound margin stake` of
  `componentWealth` and `efactor` rather than a `StudySpec` and `λ`.
- `evidence_append`: stated over the explicit `bound margin` and `stakes` of
  `evidence` rather than a `StudySpec` and `λs`.
- `rejectNull_implies_verdicts`: stated over the explicit
  `minAdmitted maxAdmitted alpha` of `decide` rather than a `StudySpec`.
- `rejectNull_implies_window`: stated over the explicit
  `minAdmitted maxAdmitted alpha` of `decide` rather than a `StudySpec`; the
  conclusion `minAdmitted ≤ n ∧ 1 / alpha ≤ e` is the specification's.
- `decide_exhausted_iff`: stated over the explicit
  `minAdmitted maxAdmitted alpha` of `decide` rather than a `StudySpec`.
- `clip_abs_le`: the magnitude is written `(clip bound x).abs`, the core
  toolchain's `Rat.abs`, because the `|·|` notation belongs to Mathlib, which
  Core does not import.
