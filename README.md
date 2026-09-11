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

### `Savi.Theory`

Processes are real-valued; the core functions on exact rationals enter
through the cast to the reals. The nulls and assignment exogeneity are named
modeling assumptions; every hypothesis on a conditional expectation is one.

| Theorem | Statement |
| --- | --- |
| `EFactorNull.nonneg`, `.bounded`, `.stronglyMeasurable`, `.null` | The fields of the e-factor null: every e-factor is nonnegative, bounded, measurable at its unit's admission, and has conditional expectation given the past at most one |
| `ScoreNull.measurable`, `.null` | The fields of the score null: the score of every unit is measurable at admission and the conditional mean of its clipped score given the past is at most the margin |
| `CounterfactualNull.candidate_measurable`, `.baseline_measurable`, `.null` | The fields of the counterfactual null: both arms' scores are measurable at admission and the conditional mean of the candidate arm's clipped score minus the baseline arm's is at most the margin |
| `AssignmentExogenous.propensity_measurable`, `.arm_measurable`, `.exogenous` | The fields of assignment exogeneity: the propensity is measurable at enrollment, the arm at admission, and given the past and both arms' scores the candidate arm has conditional probability the propensity |
| `betFactor_efactorNull` | Under a valid non-`direct` specification and the score null, the betting e-factor sequence at any predictable stake process in `[0, 1]` satisfies the e-factor null |
| `ipw_efactorNull` | Under a valid `assigned` specification, exogenous assignment with propensities in `[f, 1 - f]` for `f > 0`, and the counterfactual null, the e-factor sequence of the assigned design at any predictable stake process in `[0, 1]` satisfies the e-factor null |
| `product_supermartingale` | Under the e-factor null on a finite measure, the wealth, the product of the e-factors, is a supermartingale |
| `mixture_supermartingale` | The mean over a list of stakes of one supermartingale per stake is a supermartingale, on any measure; for the empty list it is the zero process |
| `ville` | A nonnegative supermartingale starting at one reaches `a > 0` at some time with probability at most `1 / a` |
| `anytime_typeI_le` | Under a valid specification and the e-factor null of every constant-grid component over an input process, the decision on the evidence over the accepted prefix of that process is `rejectNull` at some prefix length with probability at most `alpha`, whatever verdicts the host submits |
| `anytime_typeI_le_score`, `anytime_typeI_le_paired`, `anytime_typeI_le_assigned`, `anytime_typeI_le_direct` | `anytime_typeI_le` at the inputs of each design: scored and paired inputs under the score null, assigned inputs under the hypotheses of `ipw_efactorNull`, direct inputs under the e-factor null of the host's e-factors |
| `anytime_typeI_le_rules`, `anytime_typeI_le_score_rules` | Anytime Type I control under stake rules, the evaluation path of a predictable policy: under the e-factor null of every rule's e-factor sequence over an input process, the decision on the evidence under the rules over the accepted prefix is `rejectNull` at some prefix length with probability at most `alpha`; for a score design, under the score null and rules with stakes in `[0, 1]` |
| `expected_falseRejections_le` | Across the studies charged to one account, each valid, the lower integral of the number of studies whose null holds and which reject it is at most the sum of their `alpha`, with no measurability of the verdicts assumed |
| `crossingIndex_expectation_le` | Under conditional drift `δ` with positive growth rate through a grid component `stake ≤ 1/2`, the expected first crossing index, truncated at `maxAdmitted`, is at most `waldBound s δ stake` |
| `notCrossed_by_max_le` | Under the same drift, with `2 log (K / alpha) ≤ maxAdmitted · growthRate`, which makes the growth rate positive, and standard Borel outcomes, the evidence stays below `1 / alpha` through `maxAdmitted` with probability at most `exp (-(azumaExponent s δ stake) · maxAdmitted)` |
| `Theory.integral_falseRejectionCount_le` | The error budget on the Bochner integral: under the hypotheses of `expected_falseRejections_le` and the measurability, at every prefix length of every study, of the event that every submitted verdict holds, the expected number of false rejections is at most the sum of the `alpha` |
| `Theory.measure_crossing_within_le`, `Theory.mixture_zero`, `Theory.mixture_nonneg`, `Theory.mixture_crossing_le`, `Theory.measure_mean_crossing_le` | Ville's inequality within a horizon, and for the mean over a nonempty list of components, stakes or stake rules, of nonnegative component processes starting at one; under a valid specification the mean reaches `1 / alpha` with probability at most `alpha`, the empty list included |
| `Theory.wealth_zero`, `Theory.wealth_succ`, `Theory.wealth_nonneg`, `Theory.wealth_stronglyMeasurable`, `Theory.wealth_bounded`, `Theory.wealth_integrable`, `Theory.condExp_wealth_succ_le`, `EFactorNull.integrable`, `Theory.sum_supermartingale`, `Theory.mean_supermartingale` | The wealth starts at one, multiplies by each e-factor, is nonnegative, adapted, bounded and integrable under the e-factor null, and its conditional expectation given the past does not increase; e-factors are integrable; sums and means of supermartingales over a list of components are supermartingales |
| `Theory.clip_cast`, `Theory.betFactor_cast`, `Theory.threshold_cast`, `Theory.neg_le_clip_cast`, `Theory.clip_cast_le`, `Theory.abs_clip_cast_le`, `Theory.abs_clip_le`, `Theory.abs_ratCast_le` | The casts of the clipped score, the bet factor and the threshold, and the bounds of the clipped score as reals |
| `Theory.clip_sub_margin_div_mem`, `Theory.betFactor_le_one_add`, `Theory.one_sub_le_betFactor`, `Theory.betFactor_le_two`, `Theory.abs_betFactor_le_two`, `Theory.efactorSeq_nonneg`, `Theory.efactorSeq_le_one_add`, `Theory.one_sub_le_efactorSeq`, `Theory.efactorSeq_le_two`, `Theory.efactorSeq_pos` | For `0 ≤ margin < bound`, the bet factor at a stake in `[0, 1]` lies in `[1 - stake, 1 + stake] ⊆ [0, 2]`, and is positive for a stake below one |
| `Theory.measurable_of_preimage_singleton`, `Theory.measurable_ratCast`, `Theory.measurable_of_ratCast`, `Theory.measurable_comp_rat`, `Theory.measurable_comp₂_rat`, `Theory.stronglyMeasurable_ratCast`, `Theory.efactorSeq_stronglyMeasurable`, `Theory.observedScore_measurable`, `Theory.assignedEfactorSeq_stronglyMeasurable`, `Theory.candidateIndicator_stronglyMeasurable`, `Theory.measurable_comp_prefixInputs` | Measurability of rational-valued processes, of their casts and of the e-factor sequences at admission; a function of the accepted prefix of a score design is predictable |
| `Theory.le_pastAndScores`, `Theory.measurable_candidate_pastAndScores`, `Theory.measurable_baseline_pastAndScores`, `Theory.pastAndScores_le_succ`, `Theory.pastAndScores_le` | The past together with both arms' scores of a unit contains the past, makes both scores measurable, and lies between `F n` and `F (n + 1)` |
| `Theory.prefixOf_zero`, `Theory.prefixOf_succ`, `Theory.prefixInputs_eq_prefixOf`, `Theory.prefixInputs_zero`, `Theory.prefixInputs_succ`, `Theory.componentWealth_prefixOf_cast`, `Theory.componentWealth_prefixInputs_cast`, `Theory.evidence_prefixOf_cast`, `Theory.evidence_prefixInputs_cast`, `Theory.evidenceProcessOf_eq_cast`, `Theory.evidenceProcess_eq_cast`, `Theory.evidence_paired_eq_scored`, `Theory.componentWealthWith_prefixOf_cast`, `Theory.componentWealthWith_prefixInputs_cast`, `Theory.evidenceWith_prefixOf_cast`, `Theory.evidenceWith_prefixInputs_cast`, `Theory.crossingIndex_le` | The accepted prefix of an input process grows by one input per admission, and that of a score design by one scored input; the component wealth and the evidence over it, under constant stakes and under stake rules, are the casts of the wealth and evidence processes; the paired and scored inputs of one score process have the same evidence; the first crossing index is at most `maxAdmitted` |
| `Theory.efactorSeq_eq_efactorSeqOf`, `Theory.efactorSeq_eq_efactorSeqOf_paired`, `Theory.assignedEfactorSeq_eq_efactorSeqOf`, `Theory.efactorSeqOf_directInputs`, `Theory.evidenceProcess_eq_evidenceProcessOf` | The betting sequence of a score design is the e-factor sequence of its scored and of its paired inputs, the assigned design's is that of its assigned inputs, the direct inputs' is the host's e-factor process at every stake, and the evidence process of a score design is that of its scored inputs |
| `Theory.margin_lt_bound`, `Theory.integrable_ratCast_of_bound`, `Theory.condExp_one_add_mul_sub_le`, `Theory.abs_div_le_of_le`, `Theory.abs_ipwScore_le`, `Theory.bound_le_div_min`, `Theory.ipwScore_observedScore_eq`, `Theory.condExp_ipwScore_observedScore` | A valid non-`direct` specification has `0 ≤ margin < bound`; bounded casts are integrable; a bet with a predictable nonnegative coefficient on a variable of conditional mean at most the margin has conditional expectation at most one; the weighted observed score is bounded by `bound / f`, is the indicator form of the two arms' weighted scores, and has the conditional mean of the arms' clipped difference under exogenous assignment |
| `Theory.log_one_add_ge_sub_sq`, `Theory.log_efactorSeq_le`, `Theory.log_one_sub_le_log_efactorSeq`, `Theory.growthRate_le_condExp_log` | `x - x^2 ≤ log (1 + x)` for `x ≥ -1/2`; the log e-factor at a constant stake lies in `[log (1 - stake), log (1 + stake)]`; under conditional drift its conditional mean is at least the growth rate |
| `Theory.rejectionSet_subset_crossingSet`, `Theory.mixture_measurable`, `Theory.evidenceProcessOf_measurable`, `Theory.evidenceProcess_measurable`, `Theory.measurableSet_crossingSet`, `Theory.measurableSet_rejectionSet`, `Theory.measure_crossingSet_le` | Rejection requires the evidence to reach the threshold; the evidence process of an input process is adapted and the crossing set measurable under the e-factor null of every component, and the rejection set is measurable when the verdict events are; the crossing set has probability at most `alpha` |
| `Theory.wealth_efactorSeq_pos`, `Theory.wealth_efactorSeq_adapted`, `Theory.logWealth_zero`, `Theory.logWealth_succ`, `Theory.abs_log_efactorSeq_le`, `Theory.abs_logWealth_le`, `Theory.logWealth_stronglyMeasurable`, `Theory.log_efactorSeq_integrable`, `Theory.logWealth_integrable`, `Theory.logWealth_sub_growth_submartingale`, `Theory.threshold_le_evidenceProcess`, `Theory.crossingIndex_le_hittingBtwn`, `Theory.logWealth_hittingBtwn_le` | The wealth at a constant stake is positive and adapted; the log-wealth is a bounded, integrable, adapted sum of log e-factors, and less the growth rate per admission it is a submartingale; a component reaching `K / alpha` puts the evidence at the threshold, so the crossing index is at most the component's hitting time, at which the log-wealth is at most `log (K / alpha) + log (1 + stake)` |
| `Theory.ae_ae_condExpKernel_eq_of_stronglyMeasurable`, `Theory.hasCondSubgaussianMGF_sub_of_mem_Icc`, `Theory.condExp_ae_eq_clamp`, `Theory.centeredIncrement_zero`, `Theory.centeredIncrement_succ`, `Theory.sum_centeredIncrement`, `Theory.measureReal_sum_sub_ge_le`, `Theory.wealth_le_length_mul_evidenceProcess` | Under the conditional expectation kernel a measurable bounded variable is almost surely its value; Hoeffding's lemma for an increment of bounded range centered at a version of its conditional mean; the conditional mean of a bounded variable is its own clamp; the centered increments and their sum; the Azuma–Hoeffding bound on the shortfall of the sum; a component's wealth is at most the number of components times the evidence |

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
| `foldFrom_evaluate` | continuing the component wealths gives the component wealths of the longer prefix. |
| `evaluateWith_eq_foldFrom`, `continueFrom_eq_foldFrom` | a cache entry or stored evaluation matching by length, digest and component count is continued, whatever its components: the cached path is taken. |
| `evaluateWith_eq_of_sound` | a cache entry of a shorter prefix with matching digest and sound components gives the full fold. |
| `evaluate_cache_eq` | a cache entry matching the prefix by length, digest and components gives the full fold. |
| `prefixWealth_eq_evaluate` | under the invariant and a constant grid, the components read through the latest stored evaluation are the full fold. |
| `resume_eq` | continuing a stored evaluation matching the drained prefix equals evaluating the whole prefix. |
| `resume_components_eq` | under the invariant and a constant grid, the components `Store.resume` returns are the full fold on each of its branches. |
| `Store.mem_rowsOf`, `Store.rowsOf_append`, `Store.study_eq_some`, `Store.study_eq_none`, `Store.enrollment_eq_some`, `Store.enrollment_eq_none`, `Store.mem_scores`, `Store.latestEvaluation_mem`, `Store.excluded_eq_none`, `Store.excluded_eq_some`, `Store.admitted_eq_false`, `Store.evaluation_eq_some`, `Store.evaluation_eq_none`, `Store.budget_eq_some`, `Store.charged_append` | what the store accessors find and how they change when a row is appended. |
| `find?_append_singleton_of_isSome`, `inputOf_append`, `scoresComplete_of_inputOf`, `scoresComplete_append`, `eq_of_nodup_map`, `find?_eq_some_of_nodup_map`, `length_filterMap_of_isSome` | the list facts beneath the accessors. |
| `Store.Invariant.studiesDistinct`, `Store.Invariant.studiesValid`, `Store.Invariant.specificationDigests`, `Store.Invariant.scoreDigests`, `Store.Invariant.statusTerminal` | the study rows: distinct identities, valid specifications, the two digest columns, and terminal status exactly when a terminal evaluation is set. |
| `Store.Invariant.enrollmentsRegistered`, `Store.Invariant.enrollmentsDense`, `Store.Invariant.unitsDistinct`, `Store.Invariant.selectionRecorded`, `Store.Invariant.armsWithPropensity`, `Store.Invariant.armsFromTickets`, `Store.Invariant.propensitiesRecorded` | the enrollment rows: of registered studies, dense ordinals, distinct units, selection decided by the ticket, an arm exactly with a propensity, the arm decided by the propensity and ticket, and propensities inside `(0, 1)` and the adaptive floor. |
| `Store.Invariant.scoresEnrolled`, `Store.Invariant.scoresDistinct`, `Store.Invariant.scoresBounded` | the score rows: of enrolled selected units, one per unit and arm, nonnegative under `direct` and clipped otherwise. |
| `Store.Invariant.admissionsEnrolled`, `Store.Invariant.admissionsDense`, `Store.Invariant.admissionsDistinct`, `Store.Invariant.admissionsScored` | the admission rows: of enrolled selected units, dense positions, distinct units, complete scores yielding an input. |
| `Store.Invariant.exclusionsEnrolled`, `Store.Invariant.exclusionsDistinct`, `Store.Invariant.admittedNotExcluded` | the exclusion rows: of enrolled units, one per unit, disjoint from the admissions. |
| `Store.Invariant.evaluationsRegistered`, `Store.Invariant.evaluationIdsDistinct`, `Store.Invariant.evaluationsDistinct`, `Store.Invariant.evaluationsPrefix`, `Store.Invariant.evaluationsEvidence`, `Store.Invariant.evaluationsComponents`, `Store.Invariant.evaluationsRuntime` | the evaluation rows: of registered studies, distinct identities, one per prefix length, claiming a prefix of the current accepted prefix by length and digest, evidence the mean of the components, components the fold under a constant grid, the build digest. |
| `Store.Invariant.active`, `Store.Invariant.terminal`, `Store.Invariant.evaluationsDecided` | the decisions: `continue` on an active study, the terminal evaluation absorbing every later one, and the decision function applied on every non-copied row. |
| `Store.Invariant.budgetsDistinct`, `Store.Invariant.budgetsNonneg`, `Store.Invariant.chargesRegistered`, `Store.Invariant.chargesDistinct`, `Store.Invariant.chargesAccounts`, `Store.Invariant.chargesBounded` | the error budgets: distinct accounts with nonnegative bounds, each charge a registered study's `alpha` on its named account, one charge per study, every charge on an existing account, charges within the bound. |
| `Store.Invariant.initial` | the store before any operation has them, given `budgetsDistinct` and `budgetsNonneg`. |
| `Store.Invariant.step` | every store-changing operation preserves them. |
| `Store.Invariant.study_of_mem`, `Store.Invariant.enrollment_of_mem` | a registered study and an enrolled unit are found by their identities. |
| `inputs_length` | under the invariant every admission contributes one input. |
| `specification_immutable` | no operation changes a study row's identity, specification, specification digest or score digest. |
| `evaluation_binds_spec` | every evaluation row names a registered study whose specification digest is that of its specification. |
| `arms_from_tickets` | on a store passing `armsFromTickets`, every recorded arm is the one its propensity decides with the ticket: the unfolding of the check; the write-order guarantee is `Store.Invariant.armsFromTickets`, carried by `Store.Invariant.step`. |
| `admit_excludes_disjoint` | under the invariant, no unit is both admitted and excluded. |
| `terminal_absorbing` | under the invariant, every evaluation at a prefix at least as long as one deciding other than `continue` repeats its decision. |
| `admit_excludes_disjoint_of_check`, `terminal_absorbing_of_check` | the same two statements on a store passing `admittedNotExcluded` and `evaluationsAbsorbing`: the unfolding of each check. |
| `terminal_set_once` | no operation changes a study's terminal evaluation once it is set. |
| `enrollmentsDense_preserved`, `admissionsScored_preserved`, `valuationFixed_preserved` | every operation preserves the three predicates of the specification. |
| `enrollmentsDense_of_invariant`, `admissionsScored_of_invariant`, `valuationFixed_of_invariant`, `admissionsDense_of_invariant`, `armsFromTickets_of_invariant`, `propensitiesWithinFloor_of_invariant`, `selectionRecorded_of_invariant`, `admittedNotExcluded_of_invariant`, `evaluationsAbsorbing_of_invariant`, `evaluationsSound_of_invariant`, `budgetsDistinct_of_invariant`, `budgetsNonneg_of_invariant` | a store the operations built passes every shipped check. |

Deviations of this layer are recorded under "Phase 4: runtime" in
`docs/deviations.md`.

## License

Apache-2.0. See [LICENSE](LICENSE).
