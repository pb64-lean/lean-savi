# lean-savi

[![CI](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml)
[![Assurance](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

lean-savi is a Lean 4 library and service for safe anytime-valid inference. It
owns the sequential-evidence side of a study while knowing nothing about the
subject of the study: enrollment order, selection, assignment, tickets,
propensities, admission order, clipping, stakes, e-factors, mixtures,
decisions, error budgets, and their persistence. The host owns the outcome
type, the score function, the exclusion rules and the meaning of the null.

The design input is the specification in [`docs/spec.tex`](docs/spec.tex)
(rendered as [`docs/spec.pdf`](docs/spec.pdf)). Every theorem the
specification attaches to an interface or a persistence invariant is proved in
Lean with no `sorry`, no custom axioms and no `native_decide`, and the runtime
computes with exact rationals throughout.

> [!IMPORTANT]
> lean-savi is pre-release software. The `0.1.0` module version is a
> development coordinate, not a compatibility promise, and public APIs may
> change before the first release.

## Layout

| Path | Import | Contents |
| --- | --- | --- |
| `lean/Savi.lean` | `Savi` | The public facade |
| `lean/Savi/Core` | `Savi.Core` | Clipping, betting e-factors, component wealth, evidence, decisions |
| `lean/Savi/Spec` | `Savi.Spec` | The study specification, its validity, the host boundary, selection, allocation |
| `lean/Savi/Theory` | `Savi.Theory` | The nulls, supermartingale and anytime-validity theorems (Mathlib) |
| `lean/Savi/Runtime` | `Savi.Runtime` | The store relations, the operations, the evaluation cache, digests |
| `lean/Savi/Store` | `Savi.Store` | The PostgreSQL store over the migrations and queries in `sql/` |
| `lean/Savi/Service` | `Savi.Service` | The transport-agnostic request and response encoding |
| `lean/Test` | | Cross-package tests and fixtures |
| `integration/downstream` | | A separate Bazel root that consumes the module |

The dependency direction is Core ← Spec ← Theory, Runtime ← Store ← Service.
Bazel is the authoritative build; the Lake project mirrors the layout for
editors.

## Prerequisites

- Bazel or Bazelisk using [`.bazelversion`](.bazelversion);
- elan, with the toolchain named in [`lean-toolchain`](lean-toolchain), which
  is the release Mathlib's pin selects;
- Nix, used by the persistence layer's build rules to provision PostgreSQL for
  generation and live tests.

```sh
elan toolchain install "$(cat lean-toolchain)"
bazel build //...
bazel test //...
```

The Mathlib cache is materialized from the single commit pinned in
[`lake-manifest.json`](lake-manifest.json) without a source fallback, limited
to the module roots the theory imports.

## Status

See [`docs/roadmap.md`](docs/roadmap.md) for the phases and
[`docs/deviations.md`](docs/deviations.md) for every place where a statement
of the specification is kept under its name in a corrected form. The theorem
inventory is consolidated in this file as the phases land.

## Theorem inventory

Every public theorem is named in the `lean_assurance_test` of its package,
and its axioms are among `propext`, `Classical.choice` and `Quot.sound` (the
check admits these three and no other; a theorem may use fewer).

### `Savi.Core`

| Theorem | Statement |
| --- | --- |
| `clip_abs_le` | For `0 ≤ bound`, `(clip bound x).abs ≤ bound` |
| `neg_le_clip`, `clip_le`, `clip_eq_of_abs_le` | The two-sided bound of the clipped score, and clipping fixes a score within the bound |
| `betFactor_nonneg` | For `0 ≤ margin < bound` and a stake in `[0, 1]`, the betting e-factor is nonnegative |
| `ipwScore_abs_le` | For `0 ≤ bound` and `0 < p < 1`, the inverse-propensity-weighted score has magnitude at most `bound / min p (1 - p)` |
| `efactor_scored_nonneg`, `efactor_paired_nonneg`, `efactor_assigned_nonneg`, `efactor_nonneg` | The e-factor of each design is nonnegative under the stated hypotheses |
| `efactor_assigned_eq` | For `0 ≤ bound` and `0 < p < 1`, the assigned e-factor is the bet on the unclipped weighted score against `bound / min p (1 - p)` |
| `betFactor_ipwScore_counterexample` | With bound 1, margin 0, stake 1, propensity 3/4 and clipped score 1 on either arm, the propensity-weighted sum of the weighted score is `0`, of the specification's assigned form is `3/2`, and of `efactor` is `1` |
| `componentWealth_nil`, `componentWealth_append`, `componentWealth_nonneg` | Wealth over the empty prefix is one, admitting a unit multiplies by its e-factor, and wealth is nonnegative when every e-factor is |
| `evidence_nil`, `evidence_append`, `evidence_nonneg` | Evidence over the empty prefix is one for a nonempty grid, admitting a unit multiplies every component before the mean, and evidence is nonnegative when every e-factor is |
| `componentWealthWith_nil`, `componentWealthWith_append`, `componentWealthWith_const`, `componentWealthWith_nonneg` | Under a stake rule, a function of the accepted prefix before each step: wealth over the empty prefix is one, admitting a unit multiplies by its e-factor at the rule's stake for the prefix before it, a constant rule gives `componentWealth`, and wealth is nonnegative when the rule's stakes on the prefixes lie in `[0, 1]` under the hypotheses of `efactor_nonneg` |
| `evidenceWith_nil`, `evidenceWith_const`, `evidenceWith_append`, `evidenceWith_nonneg` | Under one stake rule per component: evidence over the empty prefix is one for a nonempty list of rules, the constant rules of a grid give `evidence`, admitting a unit multiplies every component before the mean, and evidence is nonnegative under the same hypotheses |
| `decide_rejectNull_iff`, `rejectNull_implies_verdicts`, `rejectNull_implies_window` | Rejecting the null requires the registered minimum prefix length, the threshold and every verdict |
| `decide_exhausted_iff`, `decide_continue_iff`, `decide_vetoed_iff` | The exact conditions of the other three decisions |
| `Decision.isTerminal_iff`, `Ticket.value_lt_space`, `Ticket.lt`, `Digest.size` | A decision is terminal unless it is `continue`; tickets lie below `2^53`; digests have 32 bytes |
| `Savi.Rational.inv_nonneg`, `Savi.Rational.div_nonneg` | The inverse of a nonnegative rational and the quotient of two nonnegative rationals are nonnegative |
| `Savi.Rational.le_div_iff`, `Savi.Rational.div_le_iff` | For a positive divisor, comparisons with a quotient as comparisons with a product |
| `Savi.Rational.div_le_div_of_le_left` | A nonnegative numerator over a larger positive denominator is not larger |
| `Savi.Rational.abs_div_le` | A quotient of a bounded numerator by a denominator at least `m > 0` has magnitude at most `bound / m` |
| `Savi.Rational.sum_map_one` | The sum of a list of ones is the length of the list |

### `Savi.Spec`

| Theorem | Statement |
| --- | --- |
| `StudySpec.Valid.alpha`, `.bound`, `.window`, `.allocation`, `.floor`, `.names`, `.fixed`, `.selection`, `.stakes`, `.assignedSelection` | The conjuncts of validity, each a projection of `StudySpec.Valid` |
| `validate_ok_iff_valid` | `s.validate = .ok ()` exactly when `s.Valid` |
| `Validation.ensure_ok_iff`, `Validation.bind_ok_iff` | A check succeeds exactly when its proposition holds; two checks in sequence succeed exactly when both do |
| `StakePolicy.mem_components`, `StudySpec.components_ne_nil` | Every constant grid component lies in `(0, 1]`; a valid constant grid has a component |
| `StudySpec.componentWealth_append`, `StudySpec.evidence_append` | The Core statements read through a specification |
| `StudySpec.componentWealthWith_append`, `StudySpec.evidenceWith_const`, `StudySpec.evidenceWith_append` | The Core statements under stake rules read through a specification; the evidence under the rules of the study's stake policy is the evidence over its components |
| `StudySpec.rejectNull_implies_verdicts`, `StudySpec.rejectNull_implies_window`, `StudySpec.decide_exhausted_iff` | The Core statements read through a specification |
| `StudySpec.efactor_nonneg` | Under a valid specification of a non-`direct` design, the e-factor is nonnegative under the Core hypotheses |
| `selection_deterministic` | Selection is the registered function of the ticket alone |
| `armOf_candidate_iff`, `armOf_baseline_iff`, `armOf_of_nonpos`, `armOf_of_one_le` | The arm is `candidate` exactly when the ticket is below `p · 2^53`; a propensity at most `0` or at least `1` fixes the arm |
| `armOf_ticket_bound` | `armOf (k / 2^53) t = candidate ↔ t.value < k` |
| `armOf_candidate_count`, `Ticket.countP_below`, `Ticket.length_below`, `Counting.countP_range_lt` | For `k ≤ 2^53`, the propensity `k / 2^53` assigns the candidate arm to exactly `k` of the `2^53` tickets |
| `clampIndex_pos`, `clampIndex_lt`, `clampIndex_eq`, `clampIndex_intCast` | `clampIndex k` lies in `[1, 2^53 - 1]`, is `k` there, and is `max 1 (min k (2^53 - 1))` |
| `propensity_grid`, `propensity_pos_lt_one`, `armOf_propensity_iff` | The propensity is `k / 2^53` with `0 < k < 2^53`, lies strictly between `0` and `1`, and assigns the candidate arm exactly to the tickets below `k` |
| `allocation_within_floor_of_le_half`, `allocation_within_floor` | With an adaptive floor `f ≤ 1/2`, and so under a valid specification, the propensity lies in `[f, 1 - f]` |

## License

Apache-2.0. See [LICENSE](LICENSE).
