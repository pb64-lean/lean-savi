# Changelog

All notable changes will be documented in this file. The project has not yet
made a stable release; the `0.1.0` Bazel module and Lake package versions are
development coordinates.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Fixed

- PostgreSQL operations sharing a managed connection hold exclusive
  asynchronous ownership through transaction completion, so one call's
  rollback cannot erase another call's acknowledged writes. `Conn` owns
  the connection; low-level query callbacks receive a `Session`.
- Service registration refuses constant grids with an exponent above 1024
  or aggregate `sum(e + 1)` above 4096 before constructing dyadic stakes,
  returning `stakeGridTooLarge`. Mathematical types and codec round trips
  remain unrestricted.
- The SQL decision audit compares JSON admission limits as `numeric`,
  preserving valid limits above the `bigint` range.
- `tools/check.sh` preserves build and test failures and stops before later
  checks; contribution guidance requires successful reviewer completion and
  retention of unresolved findings across interrupted review rounds.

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
  stake-rule forms `anytime_typeI_le_rules`, `anytime_typeI_le_score_rules`,
  `anytime_typeI_le_paired_rules`, `expected_falseRejections_le_rules` (the error
  budget counting every charged study, predictable policies included),
  `anytime_typeI_le_direct_rules` and `anytime_typeI_le_assigned_rules`
  (the last through `Theory.measurable_comp_prefixOf`, predictability of a
  stake rule over any input process measurable at admission, with inputs
  carrying the discrete σ-algebra), `expected_falseRejections_le` as the
  domination of the number of false rejections by a measurable function of
  integral at most the sum of the `alpha` (`Theory.falseCrossingCount`),
  with `Theory.lintegral_falseRejectionCount_le` on the lower integral and
  `Theory.integral_falseRejectionCount_le` on the Bochner integral,
  `crossingIndex_expectation_le` with the first crossing index a stopping
  time and measurable (`Theory.crossingIndex_isStoppingTime`,
  `Theory.crossingIndex_measurable`) and `notCrossed_by_max_le` with their
  supporting lemmas; the incompatibility of the specification's form of
  assignment exogeneity, whose ticket is measurable before the unit's
  admission, with the library's under a positive floor on the propensity
  (`Theory.assignmentExogenous_not_predictable`,
  `Theory.assignmentExogenous_not_of_ticket_predictable`); the assurance
  test `theory_assurance` and the axiom check `theory_axioms_test` naming
  every public theorem of the layer; the facade imports the layer.
- `Savi.Theory.Tickets`: the modeling assumption `UniformTickets` on the
  host's entropy (the ticket drawn for each unit is measurable, uniform on
  the ticket space and independent of the past together with both arms'
  scores of the unit), the discrete σ-algebra on `Ticket`, and the theorem
  `AssignmentExogenous_of_uniformTickets`, the bridge from uniform tickets
  and the runtime's write order (propensities on the ticket grid, arms
  decided by `armOf`) to `AssignmentExogenous`, with its supporting lemmas
  `Theory.natFloor_of_grid`, `Theory.condExp_indicator_of_indep`,
  `Theory.candidateIndicator_eq_sum` and
  `Theory.condExp_candidateIndicator_eq`; every one enumerated in
  `theory_assurance` and `theory_axioms_test`.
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
  theorems `evaluate_cache_eq` and `resume_eq` (each stating that a matching
  entry is used, whatever its components, and that under sound components
  the result is the full fold), `evaluateWith_eq_of_sound`,
  `evaluateWith_eq_foldFrom`, `continueFrom_eq_foldFrom`, `foldFrom_nil`,
  `foldFrom_evaluate`, `componentWealthWith_continue`, and on the executable
  path `prefixWealth_eq_evaluate` and `resume_components_eq`.
- `Savi.Runtime.Ops`: the host record (`Host`), the refusals (`Error`) and
  the seven operations as transitions on the store (`Store.register`,
  `enroll`, `score`, `admit`, `evaluate`, `resume`, `read`; `enroll` and
  `admit` refuse, as `score` does, a host valuation whose digest is not the
  study's), with `Step` relating a store to the store after one successful
  operation.
- `Savi.Runtime.Checks`: the run-checkable predicates `enrollmentsDense`,
  `admissionsScored`, `valuationFixed`, `admissionsDense`, `armsFromTickets`,
  `propensitiesWithinFloor`, `propensitiesOnGrid` (every recorded
  propensity is `k / 2^53` with `0 < k < 2^53`, the grid form the
  exogeneity of the assignment under uniform tickets consumes),
  `selectionRecorded`, `inputsComplete` (every admission contributes one
  input to the accepted prefix), `admittedNotExcluded`,
  `evaluationsAbsorbing`, `evaluationsSound`,
  `specificationDigestsRecorded` (keyed on the study row: its digest is
  its specification's, and an identity without a study row has no
  evaluation), `evaluationsDecided` (the decision function applied on every
  row of an active study and on the terminal row, the rows repeating its
  decision excluded), `scoresBounded` (nonnegative under `direct`, clipped
  otherwise), `budgetsDistinct` and `budgetsNonneg`, each naming the query
  that evaluates it on a persisted store.
- `Savi.Runtime.Invariant` and `Savi.Runtime.Preservation`: `Store.Invariant`
  with its `initial` and `step` theorems, `specification_immutable`,
  `terminal_set_once`, `enrollment_persists`, `acceptedPrefix_persists`,
  `arms_from_tickets` and `propensities_on_grid` (over their shipped checks),
  `evaluation_binds_spec`, `admit_excludes_disjoint` and
  `terminal_absorbing` (under the invariant, with
  `evaluation_binds_spec_of_check`, `admit_excludes_disjoint_of_check` and
  `terminal_absorbing_of_check` the unfoldings of their shipped checks),
  `inputs_length`, the soundness of every predicate on a store the
  operations built, and the preservation of `enrollmentsDense`,
  `admissionsScored` and `valuationFixed` by every operation.
- `Savi.Runtime.InMemory`: the `Runtime` class with the seven operations
  over the host's monad, identities drawn from tickets (`uuidOfTickets`),
  and the in-memory runtime `InMemory` with its `Runtime` instance.
- Tests `runtime_test` (a complete study per design on exact rationals,
  every refusal, the cache path with its continued branch told from a
  rebuild, a resumption before any evaluation is stored, the terminal
  repetition, which designs record an arm, a predictable stake rule, the
  error budget, the predicates on every resulting store with one hand-built
  store per predicate on which it is `false` and one on which
  `evaluationsDecided` excludes the rows repeating a terminal decision, a
  SHA-256 vector) and `runtime_axioms_test`; the assurance target
  `runtime_assurance`.

- The persistence layer `Savi.Store` over lean-pgx and pg-lean: the schema
  of specification section 5 as the migrations `sql/migrations/0001` to
  `0013` (the schema `savi`, its enumerated types, one table per file in
  dependency order, the trigger functions and triggers, the deferred
  foreign key), one query per runtime operation and per run-checkable
  predicate under `sql/queries` with the manifest `queries.json`, and the
  generated library `SaviDb` (`//lean/Savi/Store:savi_db`); the codecs
  `Savi.Store.Decimal`, `Hex` and `Codec` (integers as decimal text, bytes
  as hexadecimal, rationals as `numeric` pairs through PostgreSQL's
  base-10000 representation, naturals and tickets as `bigint` and `integer`
  columns, the enumerated columns) with their round trips; the JSON
  encoding of `StudySpec` in `Savi.Store.Json` with
  `decodeStudySpec_encodeStudySpec`; `Savi.Store.load`, `loadStudy` and
  `loadAccount`; `Savi.Store.appended` and `write`; the PostgreSQL runtime
  `Savi.Store.Postgres` with its `Runtime` instance, one transaction per
  operation, `createBudget` and `attach`; `Savi.Store.check` and `checkSql`
  evaluating the seventeen predicates on the loaded store and through the
  shipped queries; the facade imports the layer. Tests: `store_test` (the
  codecs on exact rationals and on the stripped forms PostgreSQL returns,
  the JSON text round trip of every fixture specification, the rows a
  transition appends, the report of a store), `store_axioms_test`, the
  assurance target `store_assurance`, the live tests `live_test` and
  `live_test_17` (the runtime driven end to end through the PostgreSQL
  store on PostgreSQL 18 and 17 and the in-memory runtime from the same
  tickets for every design, a study with several conditions evaluated with
  verdicts submitted out of name order, the reports of the loaded store
  and of the shipped queries, every refusal, the resumption after a fresh
  connection, the rules the database enforces by their SQLSTATE, and the
  shipped queries against the predicates on corrupted stores) and the
  compatibility test `compat_test` across PostgreSQL 17 and 18; the test
  scripts `lean/Test/Scripts.lean`.
- The service layer `Savi.Service`: the request and response types of the
  seven calls (`Register`, `Enroll`, `Score`, `Admit`, `Evaluate`, `Resume`,
  `Read`) with their JSON encoding in `Savi.Service.Encoding` (exact
  rationals as objects of decimal numerator and denominator strings,
  digests as 64 hexadecimal digits, identities as strings, natural numbers
  as JSON numbers, each closed set by its constructor name, a refusal as
  its code and message), the tagged forms `Request` and `Response`, the
  text forms through `Lean.Json.compress` and `Lean.Json.parse` behind the
  admission `admissible` (a bracket depth bound and no fraction or exponent
  in a number), and the
  unconditional round-trip theorems of every value (`error_roundtrip`, the
  `Savi.Service.Json` round trips from `bool_roundtrip` to
  `studyView_roundtrip` with the lookup lemmas `getObjVal?_bind_mkObj`,
  `getObjVal?_mkObj_single` and `getObjVal?_mkObj_single_ne`,
  `call_name_roundtrip`, the fourteen request and response round trips,
  `request_ofCall_untagged`, `request_roundtrip` and `response_roundtrip`);
  the transport-agnostic dispatch `Savi.Service.call` through any
  `Runtime` in `Savi.Service.Calls`, refusing a predictable stake policy at
  `Register` (`predictablePolicy`: the wire encoding cannot carry a stake
  rule) and a value digest other than the study's at `Score`
  (`scoreDigestMismatch`) before the runtime; and the binding
  `Savi.Service.Http` over the toolchain's `Std.Http.Server` (target
  `//lean/Savi/Service:http`, alias `//:service_http`, kept apart from the
  facade) with `Application`, `Application.ofRuntime`, its
  `Std.Http.Server.Handler` instance routing `POST /<call>` with JSON
  bodies and answering 200, 422, 400, 404, 405 or 500, and `serve`. Tests:
  `service_test` (every value through its text form on concrete values,
  the exact text of a rational, a digest and the empty response, the
  rejection of malformed input, the acceptances the decoders make, and the
  dispatch through the in-memory runtime), `loopback_test` (the
  application served on `127.0.0.1` over the in-memory runtime and driven
  through the seven routes by a minimal HTTP/1.1 client over TCP sockets,
  the exact rationals of the evaluation asserted), `service_axioms_test`
  naming every public theorem of the layer, and the assurance target
  `service_assurance`; the facade imports the encoding and the dispatch.

- Assurance and documentation: the consolidated axiom check
  `facade_axioms_test` enumerating every public theorem of every layer, the
  facade audit `savi_assurance` with the specification's named theorems as
  its principal ones, the consumer fixture driving a study through the
  in-memory runtime and the service encoding, the README status, deviations
  outline and theorem inventory, and the open items recorded in
  `docs/deviations.md`.

- The language server target `//:lean_lsp` (`lean_lsp_server`), serving the
  workspace with the registered toolchain and the compiled closure of every
  library a buffer may import.

### Changed

- The specification is at version 1.1 (`docs/spec.tex`, `docs/spec.pdf`),
  revised against the library: every signature in it is the implementation's,
  its revision notes list the ten corrections that building the library
  found, and `docs/deviations.md` reduces the entries it resolves to a line
  naming its section.
- Statements of the specification restated in their nearest provable form,
  each under its name and recorded with its reason in `docs/deviations.md`:
  the explicit parameters of the core functions, the assigned e-factor's
  range, the added conjuncts of `StudySpec.Valid`, the structured nulls and
  the conditional-probability form of assignment exogeneity, the general
  input process of `anytime_typeI_le`, the domination form of
  `expected_falseRejections_le`, the truncated crossing index and the growth
  hypotheses of `crossingIndex_expectation_le` and `notCrossed_by_max_le`,
  the soundness hypothesis of `evaluate_cache_eq` and `resume_eq`, and the
  invariant hypothesis of `admit_excludes_disjoint`, `terminal_absorbing`
  and `evaluation_binds_spec`.

- `Savi.Rational.sum_map_one` is stated over a list of any type, not only
  a list of rationals.
