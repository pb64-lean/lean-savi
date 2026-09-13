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
(rendered as [`docs/spec.pdf`](docs/spec.pdf)), at version 1.1, which is
revised against the library: every signature in it is the implementation's,
so the specification and the implementation agree, and its revision notes
list the ten corrections that building the library found. Every theorem the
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
| `lean/Savi/Service` | `Savi.Service` | The request and response encoding of the seven calls, the dispatch, and the binding over the toolchain's HTTP/1.1 server |
| `sql/migrations`, `sql/queries` | | The persistence schema as ordered migrations and the checked queries the store and its predicates run |
| `lean/Test` | | Cross-package tests and fixtures, the axiom check command, and the consolidated axiom check over the facade |
| `integration/downstream` | | A separate Bazel root that consumes the module |

The dependency direction is Core ← Spec ← Theory and
Core ← Spec ← Runtime ← Store ← Service. The facade imports the encoding
and the dispatch of the service; its binding over the toolchain's HTTP/1.1
server is the separate target `//lean/Savi/Service:http` (alias
`//:service_http`), so a consumer of the encoding alone does not link the
server.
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

[`tools/check.sh`](tools/check.sh) runs the build, root tests and downstream
consumer fixture in order, stopping at the first failure and returning its
exit status.

## Editors

The language server is the Bazel-owned target `//:lean_lsp`, declared in the
root `BUILD.bazel` with `lean_lsp_server`:

```sh
bazel run //:lean_lsp
```

It runs `lean --server` with the registered toolchain and the compiled closure
of its `deps`, which cover every library a buffer may import, the Mathlib
cache, pg-lean, the generated database library and the test fixtures, so
neither Lake nor a sibling checkout is consulted for an opened buffer. An
editor integration that launches the canonical `//:lean_lsp` target uses it
directly. Restart the server after changing the migrations, the queries or a
`BUILD.bazel`, and add a new library to the target's `deps` when buffers may
import it. The Lake project remains for editors that drive `lake serve`; it
does not resolve pg-lean or the generated modules.

## Status

Every phase of [`docs/roadmap.md`](docs/roadmap.md) has landed. `bazel test
//...` runs, for each layer, its unit tests, its `lean_assurance_test` in
exact mode and its axiom check, plus the live PostgreSQL tests of the store
on PostgreSQL 17 and 18, the loopback test of the service binding, and the
two consolidated checks over the facade: `//lean:savi_assurance` and
`//lean/Test:facade_axioms_test`, which enumerates every public theorem of
every layer (478 at this writing) and fails when one is missing or depends
on an axiom outside the three of the toolchain. The consumer fixture under
`integration/downstream` drives a study through the in-memory runtime,
round-trips a service request, and applies a theorem of the theory.

## Deviations

Every statement of specification 1.0 that could not be stated or proved as
written was kept under its name in the nearest provable form, and
[`docs/deviations.md`](docs/deviations.md) records each change with its
reason, one entry per declaration, together with the review decisions and
the open items. Specification 1.1 states those forms, so the entries it
resolves are reduced there to a line naming its section; the entries that
remain are the library's definitions of names the specification applies
without spelling out and the mechanisms the specification leaves to the
implementation. In outline, the corrections were:

- Core: `efactor`, `componentWealth`, `evidence` and `decide` take the
  study's numbers explicitly because `StudySpec` lives in the layer above;
  the assigned design bets against the range of the inverse-propensity
  weighted score rather than the raw bound, with a named counterexample to
  the specification's form; evaluation is generalized to per-step stake
  rules with the constant grid as the constant case.
- Spec: `StudySpec.Valid` gains four conjuncts (fixed allocations inside
  `(0, 1)`, selection ratios inside `(0, 1]`, a nonempty grid, and every
  unit selected under the assigned design); `propensity` is defined on the
  ticket grid and `allocation_within_floor` needs validity; the baseline
  exclusion rule reads the stored baseline score.
- Theory: the nulls are structures carrying measurability, boundedness and
  integrability; assignment exogeneity is a conditional probability given
  the past and both arms' scores, derived from uniform independent tickets;
  the anytime guarantee is over any input process with instances per design
  and stake-rule forms; the error budget is a domination statement with a
  stake-rule form; the crossing index is truncated at the maximum and the
  exhaustion bound needs a growth condition and standard Borel outcomes.
- Runtime: the cache theorems take the soundness of the cached components
  and keep their keys load-bearing; the theorems of the invariants table
  hold under the store invariant the operations maintain, each checkable
  hypothesis shipped as a predicate with its query.
- Store: the schema lives in the `savi` schema with enumerated types for
  the closed sets and row triggers where the generator models no check;
  every constraint of the specification is enforced.
- Service: the transport is the toolchain's HTTP/1.1 server; predictable
  policies are refused on the wire; texts are admitted within a depth
  bound and without fractions or exponents.

## Theorem inventory

Every public theorem is named in the `lean_assurance_test` of its package
and in the axiom check of its layer, and its axioms are among `propext`,
`Classical.choice` and `Quot.sound` (the checks admit these three and no
other; a theorem may use fewer). The facade check `facade_axioms_test`
enumerates all of them together, and `savi_assurance` audits the facade in
exact mode with the theorems the specification names as its principal ones.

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

### `Savi.Theory`

Processes are real-valued; the core functions on exact rationals enter
through the cast to the reals. The nulls, assignment exogeneity and uniform
tickets are named modeling assumptions; every hypothesis on a conditional
expectation or on a distribution is one.

| Theorem | Statement |
| --- | --- |
| `EFactorNull.nonneg`, `.bounded`, `.stronglyMeasurable`, `.null` | The fields of the e-factor null: every e-factor is nonnegative, bounded, measurable at its unit's admission, and has conditional expectation given the past at most one |
| `ScoreNull.measurable`, `.null` | The fields of the score null: the score of every unit is measurable at admission and the conditional mean of its clipped score given the past is at most the margin |
| `CounterfactualNull.candidate_measurable`, `.baseline_measurable`, `.null` | The fields of the counterfactual null: both arms' scores are measurable at admission and the conditional mean of the candidate arm's clipped score minus the baseline arm's is at most the margin |
| `AssignmentExogenous.propensity_measurable`, `.arm_measurable`, `.exogenous` | The fields of assignment exogeneity: the propensity is measurable at enrollment, the arm at admission, and given the past and both arms' scores the candidate arm has conditional probability the propensity |
| `UniformTickets.measurable`, `.uniform`, `.indep` | The fields of uniform tickets: the ticket drawn for each unit is measurable, uniform on the ticket space (the tickets below `k` have measure `k / 2^53` for every `k ≤ 2^53`), and independent of the past together with both arms' scores of the unit |
| `AssignmentExogenous_of_uniformTickets` | Under uniform tickets on a probability measure, both arms' scores measurable, propensities measurable at enrollment and on the ticket grid, tickets measurable at admission, and every arm the one its propensity decides with its ticket (`armOf`), the assignment is exogenous; exact because the propensity `k / 2^53` is the fraction of tickets below `k` |
| `Theory.assignmentExogenous_not_predictable`, `Theory.assignmentExogenous_not_of_ticket_predictable` | Assignment exogeneity with a positive floor on the propensity, on a probability measure with both arms' scores measurable at admission, excludes an arm of unit `n + 1` measurable at time `n`, and so excludes the specification's form of exogeneity, whose ticket of unit `n + 1` is measurable at time `n`: both conclude `False` |
| `Theory.natFloor_of_grid`, `Theory.condExp_indicator_of_indep`, `Theory.candidateIndicator_eq_sum`, `Theory.condExp_candidateIndicator_eq`, `Ticket.instCountable` | The count of a propensity `k / 2^53` on the ticket grid is `⌊p · 2^53⌋₊`; on a finite measure the conditional expectation given a sub-σ-algebra of the indicator of a measurable set whose measure factors against every set of the sub-σ-algebra is the measure of the set; when the arm is the one the propensity `K / 2^53` decides with the ticket `T`, for a count `K ≤ 2^53`, the candidate indicator is `∑_{k ≤ 2^53} 1{K = k} · 1{T < k}`; given a sub-σ-algebra, a ticket uniform on the ticket space and independent of it, and a count `K ≤ 2^53` measurable for it, the candidate arm has conditional probability `K / 2^53`; tickets are countable |
| `betFactor_efactorNull` | Under a valid non-`direct` specification and the score null, the betting e-factor sequence at any predictable stake process in `[0, 1]` satisfies the e-factor null |
| `ipw_efactorNull` | Under a valid `assigned` specification, exogenous assignment with propensities in `[f, 1 - f]` for `f > 0`, and the counterfactual null, the e-factor sequence of the assigned design at any predictable stake process in `[0, 1]` satisfies the e-factor null |
| `product_supermartingale` | Under the e-factor null on a finite measure, the wealth, the product of the e-factors, is a supermartingale |
| `mixture_supermartingale` | The mean over a list of stakes of one supermartingale per stake is a supermartingale, on any measure; for the empty list it is the zero process |
| `ville` | A nonnegative supermartingale starting at one reaches `a > 0` at some time with probability at most `1 / a` |
| `anytime_typeI_le` | Under a valid specification and the e-factor null of every constant-grid component over an input process, the decision on the evidence over the accepted prefix of that process is `rejectNull` at some prefix length with probability at most `alpha`, whatever verdicts the host submits |
| `anytime_typeI_le_score`, `anytime_typeI_le_paired`, `anytime_typeI_le_assigned`, `anytime_typeI_le_direct` | `anytime_typeI_le` at the inputs of each design: scored and paired inputs under the score null, assigned inputs under the hypotheses of `ipw_efactorNull`, direct inputs under the e-factor null of the host's e-factors |
| `anytime_typeI_le_rules`, `anytime_typeI_le_score_rules`, `anytime_typeI_le_direct_rules`, `anytime_typeI_le_assigned_rules` | Anytime Type I control under stake rules, the evaluation path of a predictable policy: under the e-factor null of every rule's e-factor sequence over an input process, the decision on the evidence under the rules over the accepted prefix is `rejectNull` at some prefix length with probability at most `alpha`; for a score design, under the score null and rules with stakes in `[0, 1]`; for the direct design, under the e-factor null of the host's e-factors and any rules; for the assigned design, under the hypotheses of `ipw_efactorNull` and rules with stakes in `[0, 1]` |
| `expected_falseRejections_le` | Across the studies charged to one account, each valid, the number of studies whose null holds and which reject it is dominated at every outcome by a measurable function whose integral is at most the sum of their `alpha`, so every reading of its expectation is bounded, with no measurability of the verdicts assumed |
| `expected_falseRejections_le_rules` | The error budget under stake rules: across the studies charged to one account, each rejecting on the evidence under its own stake rules (the host's rules for a predictable policy, the constant rules of a constant grid), the number of studies whose null holds and which reject it is dominated at every outcome by a measurable function whose integral is at most the sum of their `alpha`; the constant-grid statement is its instance |
| `Theory.rejectionSetWith_subset_crossingSetWith`, `Theory.measurableSet_rejectionSetWith`, `Theory.measurableSet_crossingSetWith`, `Theory.measure_crossingSetWith_le`, `Theory.evidenceProcessWith_eq_cast`, `Theory.evidenceProcessWith_measurable`, `Theory.evidenceProcessOf_eq_evidenceProcessWith`, `Theory.crossingSet_eq_crossingSetWith`, `Theory.rejectionSet_eq_rejectionSetWith` | The evidence process under stake rules: its cast to the evidence over the accepted prefix, its measurability, the crossing and rejection sets under rules, the Ville bound on crossing under rules, and the constant grid as the instance at its constant rules |
| `Theory.falseEventCount_measurable`, `Theory.ofReal_sum_indicator_le_falseEventCount`, `Theory.lintegral_falseEventCount_le`, `Theory.falseCrossingCountWith_measurable`, `Theory.falseCrossingCount_eq_falseCrossingCountWith`, `Theory.falseRejectionCount_eq_falseRejectionCountWith`, `Theory.falseRejectionCountWith_le_falseCrossingCountWith`, `Theory.lintegral_falseCrossingCountWith_le`, `Theory.lintegral_falseRejectionCountWith_le`, `Theory.integral_falseRejectionCountWith_le` | The counting lemmas beneath both error budgets: a count of measurable events is measurable with lower integral at most the sum of their probabilities, the false crossings under rules dominate the false rejections under rules, and the lower-integral and Bochner forms of the budget under rules |
| `anytime_typeI_le_paired_rules` | Anytime Type I control under stake rules for the paired design, over paired inputs |
| `crossingIndex_expectation_le` | Under conditional drift `δ` with positive growth rate through a grid component `stake ≤ 1/2`, the expected first crossing index, truncated at `maxAdmitted`, is at most `waldBound s δ stake` |
| `notCrossed_by_max_le` | Under the same drift, with `2 log (K / alpha) ≤ maxAdmitted · growthRate`, which makes the growth rate positive, and standard Borel outcomes, the evidence stays below `1 / alpha` through `maxAdmitted` with probability at most `exp (-(azumaExponent s δ stake) · maxAdmitted)` |
| `Theory.falseCrossingCount_measurable`, `Theory.falseRejectionCount_le_falseCrossingCount`, `Theory.lintegral_falseCrossingCount_le`, `Theory.lintegral_falseRejectionCount_le` | The dominating function of the error budget, the number of studies whose null holds and whose evidence reaches the threshold: it is measurable under the e-factor null of every component, bounds the number of false rejections at every outcome, and its integral is at most the sum of the `alpha`; hence the lower integral of the number of false rejections is at most that sum |
| `Theory.integral_falseRejectionCount_le` | The error budget on the Bochner integral: under the hypotheses of `expected_falseRejections_le` and the measurability, at every prefix length of every study, of the event that every submitted verdict holds, the expected number of false rejections is at most the sum of the `alpha` |
| `Theory.measure_crossing_within_le`, `Theory.mixture_zero`, `Theory.mixture_nonneg`, `Theory.mixture_crossing_le`, `Theory.measure_mean_crossing_le` | Ville's inequality within a horizon, and for the mean over a nonempty list of components, stakes or stake rules, of nonnegative component processes starting at one; under a valid specification the mean reaches `1 / alpha` with probability at most `alpha`, the empty list included |
| `Theory.wealth_zero`, `Theory.wealth_succ`, `Theory.wealth_nonneg`, `Theory.wealth_stronglyMeasurable`, `Theory.wealth_bounded`, `Theory.wealth_integrable`, `Theory.condExp_wealth_succ_le`, `EFactorNull.integrable`, `Theory.sum_supermartingale`, `Theory.mean_supermartingale` | The wealth starts at one, multiplies by each e-factor, is nonnegative, adapted, bounded and integrable under the e-factor null, and its conditional expectation given the past does not increase; e-factors are integrable; sums and means of supermartingales over a list of components are supermartingales |
| `Theory.clip_cast`, `Theory.betFactor_cast`, `Theory.threshold_cast`, `Theory.neg_le_clip_cast`, `Theory.clip_cast_le`, `Theory.abs_clip_cast_le`, `Theory.abs_clip_le`, `Theory.abs_ratCast_le` | The casts of the clipped score, the bet factor and the threshold, and the bounds of the clipped score as reals |
| `Theory.clip_sub_margin_div_mem`, `Theory.betFactor_le_one_add`, `Theory.one_sub_le_betFactor`, `Theory.betFactor_le_two`, `Theory.abs_betFactor_le_two`, `Theory.efactorSeq_nonneg`, `Theory.efactorSeq_le_one_add`, `Theory.one_sub_le_efactorSeq`, `Theory.efactorSeq_le_two`, `Theory.efactorSeq_pos` | For `0 ≤ margin < bound`, the bet factor at a stake in `[0, 1]` lies in `[1 - stake, 1 + stake] ⊆ [0, 2]`, and is positive for a stake below one |
| `Theory.measurable_of_preimage_singleton`, `Theory.measurable_ratCast`, `Theory.measurable_of_ratCast`, `Theory.measurable_comp_rat`, `Theory.measurable_comp₂_rat`, `Theory.stronglyMeasurable_ratCast`, `Theory.efactorSeq_stronglyMeasurable`, `Theory.observedScore_measurable`, `Theory.assignedEfactorSeq_stronglyMeasurable`, `Theory.candidateIndicator_stronglyMeasurable`, `Theory.assignedInputs_measurable`, `Theory.measurable_comp_prefixOf`, `Theory.measurable_comp_prefixInputs`, `Input.instCountable` | Measurability of rational-valued processes, of their casts, of the e-factor sequences and of the assigned inputs at admission; a function of the accepted prefix of an input process measurable at admission, and so of a score design, is predictable; inputs are countable |
| `Theory.le_pastAndScores`, `Theory.measurable_candidate_pastAndScores`, `Theory.measurable_baseline_pastAndScores`, `Theory.pastAndScores_le_succ`, `Theory.pastAndScores_le` | The past together with both arms' scores of a unit contains the past, makes both scores measurable, and lies between `F n` and `F (n + 1)` |
| `Theory.prefixOf_zero`, `Theory.prefixOf_succ`, `Theory.prefixInputs_eq_prefixOf`, `Theory.prefixInputs_zero`, `Theory.prefixInputs_succ`, `Theory.componentWealth_prefixOf_cast`, `Theory.componentWealth_prefixInputs_cast`, `Theory.evidence_prefixOf_cast`, `Theory.evidence_prefixInputs_cast`, `Theory.evidenceProcessOf_eq_cast`, `Theory.evidenceProcess_eq_cast`, `Theory.evidence_paired_eq_scored`, `Theory.componentWealthWith_prefixOf_cast`, `Theory.componentWealthWith_prefixInputs_cast`, `Theory.evidenceWith_prefixOf_cast`, `Theory.evidenceWith_prefixInputs_cast`, `Theory.crossingIndex_le` | The accepted prefix of an input process grows by one input per admission, and that of a score design by one scored input; the component wealth and the evidence over it, under constant stakes and under stake rules, are the casts of the wealth and evidence processes; the paired and scored inputs of one score process have the same evidence; the first crossing index is at most `maxAdmitted` |
| `Theory.efactorSeq_eq_efactorSeqOf`, `Theory.efactorSeq_eq_efactorSeqOf_paired`, `Theory.assignedEfactorSeq_eq_efactorSeqOf`, `Theory.efactorSeqOf_directInputs`, `Theory.evidenceProcess_eq_evidenceProcessOf` | The betting sequence of a score design is the e-factor sequence of its scored and of its paired inputs, the assigned design's is that of its assigned inputs, the direct inputs' is the host's e-factor process at every stake, and the evidence process of a score design is that of its scored inputs |
| `Theory.margin_lt_bound`, `Theory.integrable_ratCast_of_bound`, `Theory.condExp_one_add_mul_sub_le`, `Theory.abs_div_le_of_le`, `Theory.abs_ipwScore_le`, `Theory.bound_le_div_min`, `Theory.ipwScore_observedScore_eq`, `Theory.condExp_ipwScore_observedScore` | A valid non-`direct` specification has `0 ≤ margin < bound`; bounded casts are integrable; a bet with a predictable nonnegative coefficient on a variable of conditional mean at most the margin has conditional expectation at most one; the weighted observed score is bounded by `bound / f`, is the indicator form of the two arms' weighted scores, and has the conditional mean of the arms' clipped difference under exogenous assignment |
| `Theory.log_one_add_ge_sub_sq`, `Theory.log_efactorSeq_le`, `Theory.log_one_sub_le_log_efactorSeq`, `Theory.growthRate_le_condExp_log` | `x - x^2 ≤ log (1 + x)` for `x ≥ -1/2`; the log e-factor at a constant stake lies in `[log (1 - stake), log (1 + stake)]`; under conditional drift its conditional mean is at least the growth rate |
| `Theory.rejectionSet_subset_crossingSet`, `Theory.mixture_measurable`, `Theory.evidenceProcessOf_measurable`, `Theory.evidenceProcess_measurable`, `Theory.measurableSet_crossingSet`, `Theory.measurableSet_rejectionSet`, `Theory.measure_crossingSet_le` | Rejection requires the evidence to reach the threshold; the evidence process of an input process is adapted and the crossing set measurable under the e-factor null of every component, and the rejection set is measurable when the verdict events are; the crossing set has probability at most `alpha` |
| `Theory.wealth_efactorSeq_pos`, `Theory.wealth_efactorSeq_adapted`, `Theory.evidenceProcess_adapted`, `Theory.crossingIndex_isStoppingTime`, `Theory.crossingIndex_measurable`, `Theory.logWealth_zero`, `Theory.logWealth_succ`, `Theory.abs_log_efactorSeq_le`, `Theory.abs_logWealth_le`, `Theory.logWealth_stronglyMeasurable`, `Theory.log_efactorSeq_integrable`, `Theory.logWealth_integrable`, `Theory.logWealth_sub_growth_submartingale`, `Theory.threshold_le_evidenceProcess`, `Theory.crossingIndex_le_hittingBtwn`, `Theory.logWealth_hittingBtwn_le` | The wealth at a constant stake is positive and adapted, so the evidence process is adapted and the first crossing index is a stopping time and measurable; the log-wealth is a bounded, integrable, adapted sum of log e-factors, and less the growth rate per admission it is a submartingale; a component reaching `K / alpha` puts the evidence at the threshold, so the crossing index is at most the component's hitting time, at which the log-wealth is at most `log (K / alpha) + log (1 + stake)` |
| `Theory.ae_ae_condExpKernel_eq_of_stronglyMeasurable`, `Theory.hasCondSubgaussianMGF_sub_of_mem_Icc`, `Theory.condExp_ae_eq_clip`, `Theory.centeredIncrement_zero`, `Theory.centeredIncrement_succ`, `Theory.sum_centeredIncrement`, `Theory.measureReal_sum_sub_ge_le`, `Theory.wealth_le_length_mul_evidenceProcess` | Under the conditional expectation kernel a measurable bounded variable is almost surely its value; Hoeffding's lemma for an increment of bounded range centered at a version of its conditional mean; the conditional mean of a bounded variable is its own clip; the centered increments and their sum; the Azuma–Hoeffding bound on the shortfall of the sum; a component's wealth is at most the number of components times the evidence |

### `Savi.Runtime`

The ten relations of the persistence schema as one `Store` value, the seven
operations as transitions on it, the digest-keyed evaluation cache, canonical
serialization and SHA-256 digests, the run-checkable predicates and the
invariant the operations maintain. Every theorem is enumerated in
`//lean/Savi/Runtime:runtime_assurance` and `runtime_axioms_test`.

| theorem | statement |
|---|---|
| `sha256_size` | pg-lean's `sha256` yields 32 bytes. |
| `acceptedPrefix_append` | admitting at a position at least every position present appends to the accepted prefix. |
| `mem_acceptedPrefix`, `length_acceptedPrefix` | the accepted prefix holds exactly the admissions, one entry each. |
| `mem_insertByPosition`, `length_insertByPosition`, `insertByPosition_eq_append` | the stable insertion beneath `acceptedPrefix`. |
| `StudySpec.length_evaluate` | one component wealth per stake rule. |
| `evidenceOf_evaluate` | the mean of the component wealths is `evidenceWith`. |
| `StudySpec.componentWealthWith_continue` | wealth after `pre ++ rest` is wealth after `pre` times the growth over `rest`. |
| `foldFrom_nil`, `foldFrom_evaluate` | stored components with one per rule continued over nothing are themselves; continuing the component wealths gives the component wealths of the longer prefix. |
| `evaluateWith_eq_foldFrom`, `continueFrom_eq_foldFrom` | a cache entry or stored evaluation matching by length, digest and component count is continued, whatever its components: the cached path is taken. |
| `evaluateWith_eq_of_sound` | a cache entry of a shorter prefix with matching digest and sound components gives the full fold. |
| `evaluate_cache_eq` | a cache entry matching the prefix by length and digest with one component per rule is returned as it is, whatever its components, and when they are the full fold so is the result; the second part alone holds on both branches, so the key hypotheses bind the first. The entry of a shorter prefix, the case the runtime continues from, is `evaluateWith_eq_of_sound`. |
| `prefixWealth_eq_evaluate` | under the invariant and a constant grid, the components read through the latest stored evaluation are the full fold. |
| `resume_eq` | a stored evaluation matching the drained prefix by length and digest with one component per rule is continued from its components over the rest, whatever they are, and when they are the full fold of the drained prefix the result is the full fold of the whole prefix; the second part alone holds on both branches, so the key hypotheses bind the first. |
| `resume_components_eq` | under the invariant and a constant grid, the components `Store.resume` returns are the full fold on each of its branches. |
| `Store.mem_rowsOf`, `Store.rowsOf_append`, `Store.study_eq_some`, `Store.study_eq_none`, `Store.enrollment_eq_some`, `Store.enrollment_eq_none`, `Store.mem_scores`, `Store.latestEvaluation_mem`, `Store.excluded_eq_none`, `Store.excluded_eq_some`, `Store.admitted_eq_false`, `Store.evaluation_eq_some`, `Store.evaluation_eq_none`, `Store.budget_eq_some`, `Store.charged_append` | what the store accessors find and how they change when a row is appended. |
| `find?_append_singleton_of_isSome`, `inputOf_append`, `scoresComplete_of_inputOf`, `scoresComplete_append`, `eq_of_nodup_map`, `find?_eq_some_of_nodup_map`, `length_filterMap_of_isSome` | the list facts beneath the accessors. |
| `Store.Invariant.studiesDistinct`, `Store.Invariant.studiesValid`, `Store.Invariant.specificationDigests`, `Store.Invariant.scoreDigests`, `Store.Invariant.statusTerminal` | the study rows: distinct identities, valid specifications, the two digest columns, and terminal status exactly when a terminal evaluation is set. |
| `Store.Invariant.enrollmentsRegistered`, `Store.Invariant.enrollmentsDense`, `Store.Invariant.unitsDistinct`, `Store.Invariant.selectionRecorded`, `Store.Invariant.armsWithPropensity`, `Store.Invariant.armsFromTickets`, `Store.Invariant.propensitiesRecorded`, `Store.Invariant.propensitiesOnGrid` | the enrollment rows: of registered studies, dense ordinals, distinct units, selection decided by the ticket, an arm exactly with a propensity, the arm decided by the propensity and ticket, propensities inside `(0, 1)` and the adaptive floor, and propensities on the ticket grid, `k / 2^53` with `0 < k < 2^53`. |
| `Store.Invariant.scoresEnrolled`, `Store.Invariant.scoresDistinct`, `Store.Invariant.scoresBounded` | the score rows: of enrolled selected units, one per unit and arm, nonnegative under `direct` and clipped otherwise. |
| `Store.Invariant.admissionsEnrolled`, `Store.Invariant.admissionsDense`, `Store.Invariant.admissionsDistinct`, `Store.Invariant.admissionsScored` | the admission rows: of enrolled selected units, dense positions, distinct units, complete scores yielding an input. |
| `Store.Invariant.exclusionsEnrolled`, `Store.Invariant.exclusionsDistinct`, `Store.Invariant.admittedNotExcluded` | the exclusion rows: of enrolled units, one per unit, disjoint from the admissions. |
| `Store.Invariant.evaluationsRegistered`, `Store.Invariant.evaluationIdsDistinct`, `Store.Invariant.evaluationsDistinct`, `Store.Invariant.evaluationsPrefix`, `Store.Invariant.evaluationsEvidence`, `Store.Invariant.evaluationsComponents`, `Store.Invariant.evaluationsRuntime` | the evaluation rows: of registered studies, distinct identities, one per prefix length, claiming a prefix of the current accepted prefix by length and digest, evidence the mean of the components, components the fold under a constant grid, the build digest. |
| `Store.Invariant.active`, `Store.Invariant.terminal`, `Store.Invariant.evaluationsDecided` | the decisions: `continue` on an active study, the terminal evaluation absorbing every later one, and the decision function applied on every row of an active study and on the terminal row (checkable as `evaluationsDecided`). |
| `Store.Invariant.budgetsDistinct`, `Store.Invariant.budgetsNonneg`, `Store.Invariant.chargesRegistered`, `Store.Invariant.chargesDistinct`, `Store.Invariant.chargesAccounts`, `Store.Invariant.chargesBounded` | the error budgets: distinct accounts with nonnegative bounds, each charge a registered study's `alpha` on its named account, one charge per study, every charge on an existing account, charges within the bound. |
| `Store.Invariant.initial` | the store before any operation has them, given `budgetsDistinct` and `budgetsNonneg`. |
| `Store.Invariant.step` | every store-changing operation preserves them. |
| `Store.Invariant.study_of_mem`, `Store.Invariant.enrollment_of_mem` | a registered study and an enrolled unit are found by their identities. |
| `inputs_length` | under the invariant every admission contributes one input. |
| `specification_immutable` | no operation changes a study row's identity, specification, specification digest or score digest. |
| `evaluation_binds_spec` | under the invariant, every evaluation row names a registered study whose specification digest is that of its specification. |
| `arms_from_tickets` | on a store passing `armsFromTickets`, every recorded arm is the one its propensity decides with the ticket: the unfolding of the check; the write-order guarantee is `Store.Invariant.armsFromTickets`, carried by `Store.Invariant.step`. |
| `propensities_on_grid` | on a store passing `propensitiesOnGrid`, every recorded propensity is `k / 2^53` with `0 < k < 2^53`: the unfolding of the check, the grid form of the propensities that `AssignmentExogenous_of_uniformTickets` consumes; the write-order guarantee is `Store.Invariant.propensitiesOnGrid`, carried by `Store.Invariant.step`. |
| `admit_excludes_disjoint` | under the invariant, no unit is both admitted and excluded. |
| `terminal_absorbing` | under the invariant, every evaluation at a prefix at least as long as one deciding other than `continue` repeats its decision. |
| `evaluation_binds_spec_of_check`, `admit_excludes_disjoint_of_check`, `terminal_absorbing_of_check` | `evaluation_binds_spec`, `admit_excludes_disjoint` and `terminal_absorbing` on a store passing `specificationDigestsRecorded`, `admittedNotExcluded` and `evaluationsAbsorbing` respectively: the unfolding of each check. |
| `terminal_set_once` | no operation changes a study's terminal evaluation once it is set. |
| `enrollment_persists` | every enrollment row before an operation is an enrollment row after it; with `Store.Invariant.unitsDistinct` the row a unit's identity finds is therefore the row written for it. |
| `acceptedPrefix_persists` | under the invariant, the accepted prefix before an operation is a prefix of the accepted prefix after it. |
| `enrollmentsDense_preserved`, `admissionsScored_preserved`, `valuationFixed_preserved` | every operation preserves the three predicates of the specification. |
| `enrollmentsDense_of_invariant`, `admissionsScored_of_invariant`, `valuationFixed_of_invariant`, `admissionsDense_of_invariant`, `armsFromTickets_of_invariant`, `propensitiesWithinFloor_of_invariant`, `propensitiesOnGrid_of_invariant`, `selectionRecorded_of_invariant`, `inputsComplete_of_invariant`, `admittedNotExcluded_of_invariant`, `evaluationsAbsorbing_of_invariant`, `evaluationsSound_of_invariant`, `specificationDigestsRecorded_of_invariant`, `evaluationsDecided_of_invariant`, `scoresBounded_of_invariant`, `budgetsDistinct_of_invariant`, `budgetsNonneg_of_invariant` | a store the operations built passes every shipped check. |

Deviations of this layer are recorded under "Phase 4: runtime" in
`docs/deviations.md`.

### `Savi.Store`

The PostgreSQL store: the schema of specification section 6 as the
migrations under `sql/migrations` (the schema `savi`, its enumerated types,
one table per file in dependency order, the trigger functions and triggers,
the deferred foreign key), one query per runtime operation and per
run-checkable predicate under `sql/queries`, the checked library `SaviDb`
that lean-pgx generates from them, the codecs between the runtime's values
and the schema's columns, the JSON encoding of the specification, the
loader and the writer, the PostgreSQL runtime and the predicates evaluated
on a persisted store. Every theorem is enumerated in
`//lean/Savi/Store:store_assurance` and `store_axioms_test`.

`Store.attach` takes ownership of an idle raw connection and returns a
managed `Store.Conn`. Attach each raw connection once, then use only the
managed connection and close it with `Conn.close`. Copies of `Conn`,
including copies in different `Store.Env` values, share one asynchronous
ownership permit. Each transaction holds that permit through commit or
rollback; row locks serialize writers using different connections.

The low-level loader, writer and generated queries use a `Store.Session`
inside `conn.withSession fun session => ...` or
`Store.transaction conn readOnly fun session => ...`. Keep the session
inside its callback and do not reacquire the same connection there. Runtime
operations, `check`, `checkSql` and `createBudget` acquire ownership themselves.

| theorem | statement |
|---|---|
| `Store.Decimal.nat?_natDigits`, `Store.Decimal.int?_int`, `Store.Decimal.parse?_string` | the decimal digits of a natural number, the signed digits of an integer and the decimal text of an integer read back as themselves. |
| `Store.Hex.value?_digit`, `Store.Hex.decode_encode` | the hexadecimal digit of a value below 16 has that value; the hexadecimal digits of bytes decode to those bytes. |
| `Digest.ofByteArray?_bytes`, `Digest.ofHexString?_toHexString` | the digest with the bytes of a digest is that digest; the hexadecimal text of a digest parses back as that digest. |
| `Store.Codec.natOfGroups_append`, `Store.Codec.natOfGroups_groups`, `Store.Codec.length_groups_pos` | the base-10000 groups of a natural number read back as that number; a positive number has a group. |
| `Store.Codec.intOfNumeric_mk`, `Store.Codec.intOfNumeric_numericOfNat`, `Store.Codec.intOfNumeric_numericOfInt` | the `numeric` value the encoder builds for a natural number, with either sign, and for an integer denotes it. |
| `Store.Codec.ratOfPair_ratToPair` | the numerator and denominator pair of a rational reads back as that rational. |
| `Store.Codec.natOfInt64?_ofNat`, `Store.Codec.natOfInt32?_ofNat`, `Ticket.ofInt64?_toInt64` | the `bigint` and `integer` column values of a natural number below the column's range, and of a ticket, read back as themselves. |
| `Arm.ofDb_toDb`, `Arm.toDb_ofDb`, `Status.ofDb_toDb`, `Status.toDb_ofDb`, `Decision.ofLabel_toLabel` | the enumerated column values of an arm and a status read back as themselves and every column value is one; the label and failing names of a decision read back as that decision. |
| `Store.Json.getObjVal?_mkObj`, `Store.Json.getObjVal?_mkObj_absent` | looking up a key of a JSON object built from pairs with distinct keys finds its value; a key absent from the pairs is not found. |
| `Store.Json.decodeNat_encodeNat`, `decodeRat_encodeRat`, `decodeDigest_encodeDigest`, `decodeDesign_encodeDesign`, `decodeAccountId_encodeAccountId`, `decodeElems_map`, `decodeList_encodeList`, `decodeOption_encodeOption`, `decodeStakePolicy_encodeStakePolicy`, `decodeSelection_encodeSelection`, `decodeAllocation_encodeAllocation`, `decodeExclusionScope_encodeExclusionScope`, `decodeExclusionRule_encodeExclusionRule`, `decodeCondition_encodeCondition` | the JSON encoding of each part of a specification decodes to it. |
| `Store.Json.encodeAllocation_ne_null`, `Store.Json.encodeAccountId_ne_null`, `Store.Json.keys_distinct`, `Store.Json.fields_keys`, `Store.Json.getObjVal?_encodeStudySpec`, `Store.Json.field_decodes` | the encodings that stand in for an optional value are never `null`; the thirteen keys of the specification's fields are distinct, and looking up a field of an encoded specification finds and decodes its value. |
| `Store.Json.decodeStudySpec_encodeStudySpec` | the JSON encoding of a specification decodes to it. |
| `Store.terminalMarks_self`, `Store.appended_self` | nothing separates a store from itself: a transition that changes nothing appends no row and marks no study terminal. |

Deviations of this layer are recorded under "Phase 5: persistence" in
`docs/deviations.md`.

#### Enforced by

The table of specification section 7, with the constraint, trigger or
shipped check of the persistence layer that discharges each invariant next
to the theorem or hypothesis attached to it. Constraint names are those of
the migrations; `check_*.sql` names the query under `sql/queries` that
evaluates the predicate of `Savi.Runtime.Checks` on a persisted store,
except `check_specification_digests_recorded.sql` and
`check_evaluations_sound.sql`, which return the rows the predicate reads
for `Savi.Store.checkSql` to evaluate it, the canonical encoding, the
SHA-256 and the exact fold not being restated in SQL.

| table | theorem or hypothesis | enforced by |
|---|---|---|
| studies | `evaluation_binds_spec` | `studies_pkey`; `evaluations_study_id_fkey` (an identity without a study row has no evaluation); the trigger `studies_forward_once` (identity, specification and digests never updated); `check_specification_digests_recorded.sql` with `Savi.Store.checkSql` |
| studies | `terminal_absorbing` | the trigger `studies_forward_once` (status `active` to `terminal` once, with the terminal evaluation); `studies_terminal_evaluation_fkey`; `check_evaluations_absorbing.sql` |
| enrollments | `AssignmentExogenous`, consumed by `ipw_efactorNull` | `enrollments_pkey` (ordinal), `enrollments_study_id_unit_id_key`, `scores_study_id_unit_id_fkey` (no score row without its enrollment row), the trigger `enrollments_arm_propensity` (arm and propensity recorded together), `enrollments_ticket_check`; `check_enrollments_dense.sql`, `check_arms_from_tickets.sql`, `check_propensities_on_grid.sql` |
| enrollments | `allocation_within_floor` | the trigger `enrollments_arm_propensity` (positive denominator); `check_propensities_within_floor.sql` |
| enrollments | `selection_deterministic` | `enrollments_ticket_check`; `check_selection_recorded.sql` |
| scores | `ValuationFixed` hypothesis of `anytime_typeI_le` | `scores_study_id_unit_id_arm_key` (one value per unit and arm); the trigger `studies_forward_once` (`score_digest` bound to the study); `check_valuation_fixed.sql` |
| scores | `betFactor_nonneg` | the trigger `scores_positive_denominator`; the refusal `negativeEFactor` on entry; `check_scores_bounded.sql` |
| admissions | `acceptedPrefix_append` | `admissions_pkey` (position), `admissions_study_id_unit_id_key`, `admissions_study_id_unit_id_fkey`, `admissions_position_check`; `check_admissions_dense.sql`, `check_admissions_scored.sql`, `check_inputs_complete.sql` |
| exclusions | `admit_excludes_disjoint` | `admissions_study_id_unit_id_key` and `exclusions_pkey` (disjoint unique keys), `exclusions_study_id_unit_id_fkey`; the scope by the type of `Valuation.excludeByBaseline`; `check_admitted_not_excluded.sql` |
| evaluations | `evidence_append`, `evaluate_cache_eq`, `resume_eq`, `anytime_typeI_le` | `evaluations_pkey`, `evaluations_study_id_prefix_length_runtime_digest_key` (keyed by prefix), the trigger `evaluations_positive_denominator`, `evaluations_prefix_length_check`; `check_evaluations_sound.sql` with `Savi.Store.checkSql` |
| evaluation components | `componentWealth_append` | `evaluation_components_pkey`, `evaluation_components_evaluation_id_fkey`, `evaluation_components_component_check`, the trigger `evaluation_components_positive_denominator` |
| verdicts | `rejectNull_implies_verdicts`, `rejectNull_implies_window` | `verdicts_pkey`, `verdicts_evaluation_id_fkey`; the decision function; `check_evaluations_decided.sql` |
| error budget charges | `expected_falseRejections_le` | `error_budget_charges_study_id_key` (one charge per study), `error_budget_charges_pkey`, `error_budget_charges_account_id_fkey`, `error_budget_charges_study_id_fkey`, the triggers `error_budgets_positive_denominator` and `error_budget_charges_positive_denominator`; the refusal `budgetExceeded`; `check_budgets_distinct.sql`, `check_budgets_nonneg.sql` |

The rows are appended and never updated, and the study status moves
forward once, on every client: the triggers `<table>_append_only` refuse
every update of the other nine tables and `studies_forward_once` refuses
every update of a study row but the one move. The live tests `live_test`
and `live_test_17` drive the runtime through the PostgreSQL store on
PostgreSQL 18 and 17 against the in-memory runtime.
The decision audit compares the specification's admission limits as
`numeric`, so a valid JSON limit above the `bigint` range does not overflow
the query.

### `Savi.Service`

The service surface of specification section 8: the request and response
types of the seven calls (`Register`, `Enroll`, `Score`, `Admit`,
`Evaluate`, `Resume`, `Read`) with their JSON encoding in
`Savi.Service.Encoding` (exact rationals as objects of decimal numerator and
denominator strings, digests as 64 hexadecimal digits, identities as
strings, natural numbers as JSON numbers, each closed set by its constructor
name, a refusal as its code and message), the tagged forms `Request` and
`Response` for a transport that multiplexes calls, the transport-agnostic
dispatch `Savi.Service.call` through any `Runtime` in `Savi.Service.Calls`,
and the binding `Savi.Service.Http` over the toolchain's `Std.Http.Server`
with one route per call. Every theorem is enumerated in
`//lean/Savi/Service:service_assurance` and `service_axioms_test`; every
round trip is unconditional, the well-formedness of a digest and of a
ticket being carried by the value.

Registration admits a constant grid only when every exponent is at most
1024 and the sum of `e + 1` over its exponents is at most 4096. These fixed
service bounds limit both denominator bit lengths and the component count.
The check runs before the runtime constructs any dyadic stake; an excess
returns `stakeGridTooLarge` with HTTP 422. The specification, in-process
runtime and generic codecs remain unrestricted, and their round-trip
theorems retain the statements listed below.

| theorem | statement |
|---|---|
| `Service.Json.getObjVal?_bind_mkObj`, `Service.Json.getObjVal?_mkObj_single`, `Service.Json.getObjVal?_mkObj_single_ne` | looking up a key of a JSON object built from pairs with distinct keys and decoding it yields what the key's value decodes to; looking up the key of a one-key object finds its value, and looking it up under another key fails. |
| `Service.Json.bool_roundtrip`, `string_roundtrip`, `ticket_roundtrip`, `arm_roundtrip`, `studyId_roundtrip`, `unitId_roundtrip`, `evaluationId_roundtrip`, `status_roundtrip` | the JSON encoding of a Boolean, a string, a ticket, an arm, each identity and a status decodes to it. |
| `Service.Json.encodeString_ne_null`, `encodeRat_ne_null`, `encodeArm_ne_null`, `encodeEvaluationId_ne_null` | the encodings that stand in for an optional value are never `null`. |
| `Service.Json.attribute_roundtrip`, `enrollmentData_roundtrip`, `enrollment_roundtrip`, `verdict_roundtrip`, `decision_roundtrip`, `evaluation_roundtrip`, `study_roundtrip`, `score_roundtrip`, `admission_roundtrip`, `exclusion_roundtrip`, `studyView_roundtrip` | the JSON encoding of enrollment data and its attributes, an enrollment, a verdict, a decision, an evaluation, a study row, a score row, an admission, an exclusion and a study with its relations decodes to it. |
| `Service.error_roundtrip`, `Service.call_name_roundtrip` | the JSON encoding of a refusal decodes to it; the name of a call names that call. |
| `Service.registerRequest_roundtrip`, `enrollRequest_roundtrip`, `scoreRequest_roundtrip`, `admitRequest_roundtrip`, `evaluateRequest_roundtrip`, `resumeRequest_roundtrip`, `readRequest_roundtrip` | the JSON encoding of the request of each call decodes to it. |
| `Service.registerResponse_roundtrip`, `enrollResponse_roundtrip`, `scoreResponse_roundtrip`, `admitResponse_roundtrip`, `evaluateResponse_roundtrip`, `resumeResponse_roundtrip`, `readResponse_roundtrip` | the JSON encoding of what each call returns decodes to it. |
| `Service.request_ofCall_untagged`, `Service.request_roundtrip`, `Service.response_roundtrip` | the untagged object of a request, read as a request of its call, is that request; the tagged forms of a request and of a response decode to them. |

Deviations of this layer are recorded under "Phase 6: service" in
`docs/deviations.md`.

#### Routes

The binding serves one route per call, `POST /<call>` with a JSON body,
and answers with the response object of the call. Rationals are
`{"num": "<decimal>", "den": "<decimal>"}`, digests 64 hexadecimal digits,
identities strings, natural numbers JSON numbers; `<StudySpec>` is the
store's encoding of the specification, `<Enrollment>`, `<Evaluation>` and
`<StudyView>` the objects of `Savi.Service.Encoding`.

| Call | Route | Request body | 200 body | Refusal codes beyond the runtime's |
| --- | --- | --- | --- | --- |
| Register | `POST /register` | `{"specification": <StudySpec>}` | `{"study": "<StudyId>"}` | `predictablePolicy`, `stakeGridTooLarge` |
| Enroll | `POST /enroll` | `{"study", "unit", "data": {"attributes": [{"name", "value"}, …]}}` | `<Enrollment>` | |
| Score | `POST /score` | `{"study", "unit", "arm": null \| "baseline" \| "candidate", "value": <Rat>, "valueDigest": <Digest>}` | `{}` | `scoreDigestMismatch` (before the runtime) |
| Admit | `POST /admit` | `{"study", "unit"}` | `{"rule": null \| "<rule>"}` | |
| Evaluate | `POST /evaluate` | `{"study", "verdicts": [{"name", "holds", "inputsDigest"}, …]}` | `<Evaluation>` | |
| Resume | `POST /resume` | `{"study"}` | `<Evaluation>` | |
| Read | `POST /read` | `{"study"}` | `<StudyView>` | |

| Outcome | Status | Body |
| --- | --- | --- |
| the call returned | 200 | the response object |
| a refusal, the runtime's or the dispatch's | 422 Unprocessable Content | `{"code", "message"}` with the refusal's code |
| the body is not JSON, exceeds the bracket depth bound, carries a fraction or exponent in a number, or is not the route's request | 400 Bad Request | `{"code": "malformedRequest", …}` |
| the path is none of the seven | 404 Not Found | `{"code": "unknownRoute", …}` |
| a route requested with a method other than `POST` | 405 Method Not Allowed, `Allow: POST` | `{"code": "methodNotAllowed", …}` |
| the host's run raised a failure that is not a refusal | 500 Internal Server Error | `{"code": "failure", …}` |

The refusal codes are the constructor names of `Savi.Error`
(`invalidSpecification`, `scoreDigestMismatch`, `stakeRuleMismatch`,
`duplicateStudy`, `unknownStudy`, `unknownAccount`, `budgetExceeded`,
`duplicateUnit`, `notEnrolled`, `notSelected`, `unregisteredRule`,
`armRequired`, `armNotAllowed`, `alreadyScored`, `negativeEFactor`,
`alreadyAdmitted`, `scoresIncomplete`, `verdictsMismatch`,
`alreadyEvaluated`, `duplicateEvaluation`) and the dispatch's
`predictablePolicy` and `stakeGridTooLarge`. A host serves the application with
`Savi.Service.Http.serve address (Application.ofRuntime run)`, where `run`
executes the host's runtime monad in `IO` and translates its refusals; the
loopback test `//lean/Savi/Service:loopback_test` serves the in-memory
runtime and drives a study through the seven routes.

## License

Apache-2.0. See [LICENSE](LICENSE).
