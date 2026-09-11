# Changelog

All notable changes will be documented in this file. The project has not yet
made a stable release; the `0.1.0` Bazel module and Lake package versions are
development coordinates.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- Standalone Bazel and Lake project definitions with archive-pinned public
  `rules_lean`, `lean-pgx`, `pg-lean` and `tls13-lean` dependencies, a Mathlib
  cache pinned to one commit with a matching Lean release, Apache-2.0
  licensing, and public contribution, security and conduct documentation.
- The core layer `Savi.Core`: digests, tickets, arms, designs, per-unit
  inputs, verdicts and decisions; `clip`, `betFactor`, `ipwScore`, `efactor`,
  `componentWealth`, `evidence` and `decide` on exact rationals; the theorems
  `clip_abs_le`, `betFactor_nonneg`, `ipwScore_abs_le`, `efactor_nonneg`,
  `componentWealth_append`, `evidence_append`, `rejectNull_implies_verdicts`,
  `rejectNull_implies_window` and `decide_exhausted_iff` with their supporting
  lemmas, `efactor_assigned_eq`, and the named counterexample
  `betFactor_ipwScore_counterexample` to the specification's assigned
  e-factor; the arithmetic helpers `Savi.Rational`; unit tests on exact
  rationals and an axiom check naming every public theorem of the layer.
- The specification layer `Savi.Spec`: `StudySpec`, `StudySpec.Valid`, the
  check `StudySpec.validate` with `validate_ok_iff_valid` and a `Decidable`
  instance, the stake policies, the host boundary (`Valuation`,
  `EnrollmentData`, `pairedScore`, `TicketSource`), the evaluation functions
  read through a specification, and `selected`, `armOf` and `propensity`
  with `selection_deterministic`, `armOf_ticket_bound`,
  `armOf_candidate_count`, `propensity_grid`, `propensity_pos_lt_one` and
  `allocation_within_floor`; unit tests and an axiom check naming every
  public theorem of the layer.
- Stake rules: `componentWealthWith` and `evidenceWith` in `Savi.Core`
  evaluate each component under a stake rule, a function of the accepted
  prefix before each step, with `componentWealthWith_nil`,
  `componentWealthWith_append`, `componentWealthWith_const`,
  `componentWealthWith_nonneg`, `evidenceWith_nil`, `evidenceWith_const`,
  `evidenceWith_append` and `evidenceWith_nonneg`; the constant grid is the
  case of constant rules. In `Savi.Spec`, the host's `StakeRule`,
  `StakePolicy.rules`, `StudySpec.componentWealthWith` and
  `StudySpec.evidenceWith` with `StudySpec.componentWealthWith_append`,
  `StudySpec.evidenceWith_const` and `StudySpec.evidenceWith_append`; unit
  tests of prefix-dependent rules on exact rationals in both layers.
- The axiom check `lean/Test/AxiomCheck.lean`: a command that enumerates every
  public theorem of a layer by name and fails the build of its test unless
  each depends on no axiom outside `propext`, `Classical.choice` and
  `Quot.sound` and every public theorem of the layer is enumerated; one
  `lean_test` per layer (`core_axioms_test`, `spec_axioms_test`).
- The theory layer `Savi.Theory` over Mathlib: the nulls `EFactorNull`,
  `ScoreNull` and `CounterfactualNull` and the assignment exogeneity
  `AssignmentExogenous` as named modeling assumptions; the input processes
  of the four designs, the e-factor, wealth, mixture and evidence processes
  with their connection to the evidence over the accepted prefix of an input
  process; the first crossing index, the growth rate, `waldBound` and
  `azumaExponent`; the theorems `betFactor_efactorNull`, `ipw_efactorNull`,
  `product_supermartingale`, `mixture_supermartingale`, `ville`,
  `anytime_typeI_le` over an arbitrary input process with its instances
  `anytime_typeI_le_score`, `anytime_typeI_le_paired`,
  `anytime_typeI_le_assigned` and `anytime_typeI_le_direct` and its
  stake-rule forms `anytime_typeI_le_rules` and
  `anytime_typeI_le_score_rules`, `expected_falseRejections_le` on the lower
  integral with `Theory.integral_falseRejectionCount_le` on the Bochner
  integral, `crossingIndex_expectation_le` and `notCrossed_by_max_le` with
  their supporting lemmas; the assurance test `theory_assurance` and the
  axiom check `theory_axioms_test` naming every public theorem of the layer;
  the facade imports the layer.

### Changed

- `Savi.Rational.sum_map_one` is stated over a list of any type, not only
  a list of rationals.
- `Savi.Runtime.Store`: the ten relations of the persistence schema as one
  `Store` value with its accessors, the accepted prefix as the admissions
  ordered by position (`acceptedPrefix`, `acceptedPrefix_append`), the
  per-unit inputs of the accepted prefix (`inputOf`, `inputs`) and
  `StudyView`.
- `Savi.Runtime.Canonical` and `Savi.Runtime.Digest`: canonical
  self-delimiting byte encodings of every digested value, SHA-256 digests
  over them through pg-lean's pure primitive (`Digest.ofBytes`, `digest`,
  `specificationDigest`, `runtimeDigest`, `sha256_size`), and the
  hexadecimal codec (`Digest.toHex`, `Digest.ofHex?`).
- `Savi.Runtime.Evaluate`: the component wealths under stake rules
  (`StudySpec.evaluate`), the evidence of stored components, the
  digest-keyed cache (`Cache`, `evaluateWith`, `continueFrom`) and the
  theorems `evaluate_cache_eq`, `resume_eq`, `evaluateWith_eq_of_sound`,
  `evaluateWith_eq_foldFrom`, `continueFrom_eq_foldFrom`,
  `foldFrom_evaluate`, `componentWealthWith_continue`, and on the executable
  path `prefixWealth_eq_evaluate` and `resume_components_eq`.
- `Savi.Runtime.Ops`: the host record (`Host`), the refusals (`Error`) and
  the seven operations as transitions on the store (`Store.register`,
  `enroll`, `score`, `admit`, `evaluate`, `resume`, `read`), with `Step`
  relating a store to the store after one successful operation.
- `Savi.Runtime.Checks`: the run-checkable predicates `enrollmentsDense`,
  `admissionsScored`, `valuationFixed`, `admissionsDense`, `armsFromTickets`,
  `propensitiesWithinFloor`, `selectionRecorded`, `admittedNotExcluded`,
  `evaluationsAbsorbing`, `evaluationsSound`, `budgetsDistinct` and
  `budgetsNonneg`, each naming the query that evaluates it on a persisted
  store.
- `Savi.Runtime.Invariant` and `Savi.Runtime.Preservation`: `Store.Invariant`
  with its `initial` and `step` theorems, `specification_immutable`,
  `terminal_set_once`, `evaluation_binds_spec`, `arms_from_tickets` (over
  its shipped check), `admit_excludes_disjoint` and `terminal_absorbing`
  (under the invariant, with `admit_excludes_disjoint_of_check` and
  `terminal_absorbing_of_check` the unfoldings of their shipped checks),
  `inputs_length`, the soundness of every predicate on a store the
  operations built, and the preservation of `enrollmentsDense`,
  `admissionsScored` and `valuationFixed` by every operation.
- `Savi.Runtime.InMemory`: the `Runtime` class with the seven operations
  over the host's monad, identities minted from tickets (`uuidOfTickets`),
  and the in-memory runtime `InMemory` with its `Runtime` instance.
- Tests `runtime_test` (a complete study per design on exact rationals,
  every refusal, the cache path with its continued branch told from a
  rebuild, a resumption before any evaluation is stored, the terminal
  repetition, which designs record an arm, a predictable stake rule, the
  error budget, the predicates with one hand-built store per predicate on
  which it is `false`, a SHA-256 vector) and `runtime_axioms_test`; the
  assurance target `runtime_assurance`.
