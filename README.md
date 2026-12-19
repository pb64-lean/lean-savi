# lean-savi

[![CI](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml)
[![Assurance](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

lean-savi is a Lean 4 library for anytime-valid sequential inference. Register a
study, admit scored observations one at a time, and inspect the evidence after
any prefix. The runtime uses exact rational arithmetic and runs in memory or
on PostgreSQL. The host supplies outcomes, their valuation, exclusions and
verdicts. Lean theorems state which assumptions on the data-generating process
give a bound on the chance of ever rejecting a true null.

The library is in pre-release development. Its public API and `0.1.0` Bazel
module coordinate may change before the first release.

## Quickstart

### Run a study in memory

This example registers a scored study with one constant stake. The score is
the outcome itself, clipped to a bound of one. For this single registration,
each ticket draw returns zero. The returned store contains the original specification.

```lean
import Savi.Runtime
import Savi.Theory

open Savi

def spec : StudySpec :=
  { design := .scored, bound := 1, margin := 0, alpha := 1 / 20
    minAdmitted := 1, maxAdmitted := 10, stakes := .constantGrid [0]
    selection := .all, allocation := none, exclusions := [], conditions := []
    scoreDigest := Digest.ofBytes "identity-score-v1".toUTF8, budgetAccount := none }

def host : Host Rat :=
  { valuation := ⟨spec.scoreDigest, id, fun _ => none, fun _ => none⟩
    stakeRule := none }

local instance : TicketSource Id where
  draw := ⟨0, by decide⟩

def registered : Bool :=
  let program : InMemory Rat Id StudyId := Runtime.register spec
  match InMemory.run program host (Store.initial []) with
  | .ok (studyId, store) => (store.study studyId).map Study.specification == some spec
  | .error _ => false

#eval registered         -- true
#check anytime_typeI_le  -- the bound under the per-component e-factor nulls
```

Run this registration from the repository root with
`(cd integration/downstream && bazel test //:layer_api_test)`. The full facade
example goes on to enroll, score and admit two units, then checks their exact
evidence and decisions. [Layer consumer](integration/downstream/LayerApiTest.lean) ·
[Full study](integration/downstream/PublicApiTest.lean)

### Run a certified study

Import `Savi.Protocol` to separate actor requests from trusted source moves.
With `Savi.Protocol` open, fix an `Authority` and call
`CertifiedState.initial authority Seed budgets`. It returns `some state`
for distinct accounts with nonnegative bounds. Run each move with
`(state.run move).run seed`. Keep the returned seed even on refusal and
advance the certified state only on success. Each state carries the invariant
for that authority.

The actor registers a funded study, requests enrollment, submits verdicts
and inspects results. Each study can use only offers from its registration
cursor onward, in strictly increasing source order. During intake, several
studies can enroll the same offered unit. **Before exposure, the trusted
source closes intake for that unit across all studies with `TrustedMove.release`.**
Only then can `finalizeOutcome` deliver outcomes to eligible enrollments.
Late or missing outcomes never reopen intake. The trusted source settles
the longest complete prefix in enrollment order.
A rejection receipt identifies the deciding evaluation, specification and
input prefix digests, and charged account. The evaluation’s components replay
under the authority’s resolved stake rules. [Certified protocol](docs/deviations.md#certified-protocol)

Run `bazel test //lean/Savi/Protocol:protocol_test` for [executable examples](lean/Savi/Protocol/Test/ProtocolTest.lean)
of all four designs. For anytime inference, import `Savi.ProtocolSoundness`.
Give `Protocol.execTrace` a trusted environment and any strategy from public
transcripts to optional requests. Every strategy generates a certified trace,
even if it passes indefinitely. Select the study by a function `Ω → StudyId`
so each path can follow the UUID actually returned by registration.
The in-memory bounds cover stored decisions and returned rejection receipts
when the executed trace meets the [source, entropy and scientific assumptions](docs/deviations.md#certified-inference).
Run `bazel test //lean/Test:protocol_soundness_test` for the
[executed history and probability witnesses](lean/Test/ProtocolSoundnessTest.lean).

To persist a certified study, import `Savi.ProtocolStore` and run each move with
`ProtocolStore.PostgresProtocol.runMove authority codec conn draw move`. One
move is one transaction: it writes the runtime rows and the journal rows
together, and a refusal or a failure rolls both back. `ProtocolStore.refusal?`
reads a refusal from the error. `checkProtocol` and `checkProtocolSql` audit
a stored journal. [Protocol journal](docs/deviations.md#postgresql-persistence)

### Use from another Bazel module

Start with the downstream fixture's `MODULE.bazel` and adjust the checkout path.
Bzlmod resolves overrides in the root module, so copy **all four**
`archive_override` blocks for `rules_lean`, `lean-pgx`, `pg-lean` and `tls13-lean`
with their checksums and the `rules_lean` patch settings. Bazel resolves archive
patches in the consumer's root module, so copy the `patches` directory there. The
`rules_lean` patch links Mathlib's `importGraph` dependency with the native
Lake archive from the toolchain selected for the cache.
[Downstream module](integration/downstream/MODULE.bazel) · [Bazel patches](patches)

```starlark
# MODULE.bazel (alongside the four archive_override blocks)
bazel_dep(name = "lean-savi", version = "0.1.0")
local_path_override(module_name = "lean-savi", path = "../lean-savi")
bazel_dep(name = "rules_lean", version = "0.1.0")

lean_dev = use_extension("@rules_lean//lean:extensions.bzl", "lean", dev_dependency = True)
lean_dev.nix_toolchain(
    name = "lean4",
    attr = "lean4_upstream_std_http",
    nix_file = "@rules_lean//nix:toolchain.nix",
    nix_file_deps = [
        "@rules_lean//nix:default.nix",
        "@rules_lean//nix:lean-overlay.nix",
        "@rules_lean//nix:patches/0001-http-duplex.patch",
        "@rules_lean//nix:patches/0002-http-upgrade.patch",
        "@rules_lean//nix:patches/0003-signal-selector.patch",
        "@rules_lean//nix:sources.json",
    ],
)
use_repo(lean_dev, "lean4_toolchain")
register_toolchains("@lean4_toolchain//:all", dev_dependency = True)
```

```text
# .bazelrc
common --enable_bzlmod
common --lockfile_mode=error
test --test_output=errors
```

Generate the consumer lockfile once with `bazel mod graph --lockfile_mode=update`.
In a Lean target's `deps`, choose `@lean-savi//:core`, `@lean-savi//:spec`,
`@lean-savi//:theory`, `@lean-savi//:runtime` or `@lean-savi//:protocol` for the corresponding layer.
Use `@lean-savi//:protocol_soundness` for the certified probability bounds
without the database client.
`@lean-savi//:store`, `@lean-savi//:protocol_store` and the full facade
`@lean-savi//:savi` also use Nix to
provision PostgreSQL during schema and query generation.

### Build and test this checkout

Install Nix and Bazel 8.5.0 (or Bazelisk, which reads `.bazelversion`).
Bazel uses the pinned Nix toolchain for Lean 4.35.0 and the Mathlib v4.35.0
cache. The experiments server requires the `lean4_upstream_std_http` patches
from [rules_lean at `1113dfd`](https://github.com/pb64-lean/rules_lean/tree/1113dfd84f3931edfe359710dc3bd3f4749d6307/nix/patches).
They propagate HTTP framing errors to request body readers. Both Bazel roots
select that toolchain. To check Core, Spec, Theory, Runtime and Protocol, run

```sh
bazel build //:core //:spec //:theory //:runtime //:protocol
bazel test //lean/Savi/Core/... //lean/Savi/Spec/... //lean/Savi/Theory/... \
  //lean/Savi/Runtime/... //lean/Savi/Protocol/... //lean/Test:core_test //lean/Test:spec_test \
  //lean/Test:core_axioms_test //lean/Test:spec_axioms_test //lean/Test:theory_axioms_test
```

For a standalone Lake build, use the Lean release in `lean-toolchain`.
Lake and Bazel share the same pins for
[lean-pgx](https://github.com/pb64-lean/lean-pgx/tree/763b7142fe4bec3ec52661e4fc8107f0894be1a2),
[pg-lean at `0e64ec3`](https://github.com/pb64-lean/pg-lean/tree/0e64ec3b5a895ffcde83530d8e22da10317aaeef) and
[tls13-lean at `025ec49`](https://github.com/pb64-lean/tls13-lean/tree/025ec49c68e3a6ef5f1745d3e3e52258b44a54c7).
Lake links the test executables with the native library from `tls13-lean`.
Building it on Linux or macOS requires Bash, a C compiler, `ar`, `tar`,
`patch`, `curl` and either `sha256sum` or `shasum`.

Fetch the Mathlib artifacts used by Theory, build Core, Spec and Theory,
and run the Core and Spec unit tests with

```sh
lake exe cache get Mathlib.Probability.Martingale.OptionalStopping Mathlib.Probability.Moments.SubGaussian
lake build
lake exe core_test
lake exe spec_test
```

Run `./tools/check.sh` for the authoritative build, root
tests (including PostgreSQL 17 and 18) and external consumer checks. Bazel
fetches the required Mathlib modules from the official cache at the revision
in the committed manifest. [Verification script](tools/check.sh) ·
[Mathlib pin](lake-manifest.json)

## Layout

| Path | Import | Purpose |
| --- | --- | --- |
| `lean/Savi/Core/` | `Savi.Core` | Exact rational clipping, betting factors, wealth, evidence and decisions |
| `lean/Savi/Spec/` | `Savi.Spec` | Study validity, host valuation, selection, ticket-based assignment and allocation |
| `lean/Savi/Theory/` | `Savi.Theory` | Mathlib probability model, anytime bounds, drift and error budgets |
| `lean/Savi/Runtime/` | `Savi.Runtime` | Store relations, operations, cache, digests, invariants and in-memory execution |
| `lean/Savi/Protocol/` | `Savi.Protocol` | Prospective enrollment, authoritative scoring, ordered settlement and funded receipts |
| `lean/Savi/Store/` | `Savi.Store` | PostgreSQL runtime, codecs and persisted checks |
| `lean/Savi/ProtocolStore/` | `Savi.ProtocolStore` | Protocol journal in PostgreSQL, one move per transaction, its query contract and journal checks |
| `lean/Savi/Soundness.lean` | `Savi.Soundness` | Rejections and error bounds on runtime traces |
| `lean/Savi/ProtocolSoundness.lean` | `Savi.ProtocolSoundness` | Executable strategies, predictable ticket selection and certified error bounds |
| `lean/Savi/StoreSoundness.lean` | `Savi.StoreSoundness` | PostgreSQL trace guarantees under `Postgres.Faithful` and under the query contracts |
| `lean/Savi.lean` | `Savi` | Public facade importing all seven layers |
| `sql/migrations/`, `sql/queries/` | — | Ordered schema migrations and checked queries |
| `apps/experiments/` | — | Example HTTP application for two-arm experiments |
| `lean/Test/` | — | Cross-package unit and axiom checks and shared fixtures |
| `lean/Test/Experiments/` | — | Unit and live PostgreSQL tests of the experiments application |
| `integration/downstream/` | — | Standalone Bazel consumer of the public layers and facade |

Core uses only the Lean toolchain. Spec depends on Core. Theory and Runtime
each depend on Spec. Protocol and Store independently extend Runtime.
ProtocolStore joins them without Mathlib.
ProtocolSoundness joins Protocol with Soundness without a database dependency. For
editing across the full tree, `bazel run //:lean_lsp` starts the Lean language
server with this dependency graph, including the generated database modules.

The experiments application exposes registration, assignment, finalized outcomes
and results over HTTP. It listens on loopback and relies on a TLS reverse proxy
with idle timeouts for external access. [Application guide](apps/experiments/README.md) ·
[Security policy](SECURITY.md)

## Principal Theorems

**[Complete theorem inventory for the library and experiments application](docs/theorems.md)**

The facade [pins 461 principal theorems](lean/BUILD.bazel) among the library’s
885 public theorems. The tables highlight selected results.
Names are relative to `Savi`. On a probability space, the anytime bounds
cover arbitrary host verdicts. Rejection is contained in a
measurable evidence crossing, so the bound applies to its **outer measure**
even when the verdict event is nonmeasurable.
[Modeling assumptions and limits](docs/deviations.md)

| Theorem | Guarantee |
| --- | --- |
| `anytime_typeI_le`, `anytime_typeI_le_rules` | For a valid study, ever rejecting at an accepted prefix has outer measure at most `alpha`. Assume `EFactorNull` for each constant-grid component, or for each rule applied to the preceding prefix. |
| `expected_falseRejections_le`, `expected_falseRejections_le_rules` | Fix a finite family of valid studies. For each true null, assume `EFactorNull` for every grid component or every rule, respectively. A measurable function dominates the false-rejection count pointwise and has integral at most the sum of the family’s `alpha` values. |
| `ville_cond`, `expected_falseRejections_le_adaptive`, `familywise_error_le_adaptive` | Ville’s bound allows a positive level measurable at registration. For countably many studies, assume levels and true-null events measurable at registration and measurable, conditionally valid rejections. A pathwise level budget bounds both expected false rejections and the probability of any false rejection. |
| `betFactor_efactorNull`, `ipw_efactorNull` | For predictable stakes in `[0, 1]`, the clipped-score null gives the betting-factor null for a valid non-direct study. In a valid assigned study, exogenous assignment, propensities bounded away from zero and one, and the counterfactual null give the inverse-propensity-weighted version. |
| `AssignmentExogenous_of_uniformTickets` | Uniform tickets independent of the past and both potential scores yield exogenous arms under the measurability, ticket-grid propensity and `armOf` hypotheses. |
| `ipw_efactorNull_observed`, `anytime_typeI_le_assigned_observed`, `anytime_typeI_le_assigned_observed_rules` | For valid assigned studies with a positive two-sided propensity floor, `ObservedAssignedNull` gives the e-factor and anytime bounds for grid stakes and predictable stakes in `[0, 1]`. |
| `product_supermartingale`, `mixture_supermartingale`, `ville` | Under `EFactorNull` on a finite measure, the product of e-factors is a supermartingale. A finite mean preserves the supermartingale property. A nonnegative supermartingale starting at one reaches a positive level `a` with probability at most `1/a`. |
| `crossingIndex_expectation_le` | For a valid **scored or paired** study with scores measurable at admission, lower conditional drift `δ` on clipped scores and positive growth for a grid stake at most `1/2`, the expected first evidence crossing, capped at `maxAdmitted`, is at most `waldBound s δ stake`. |
| `notCrossed_by_max_le` | Under the same design, measurability and drift hypotheses on a standard Borel space, take a grid stake at most `1/2`. If `2 log(K/alpha) ≤ maxAdmitted · growthRate` for that stake and grid size `K`, the probability of staying below threshold through the maximum is at most `exp(−azumaExponent · maxAdmitted)`. |
| `clip_abs_le`, `betFactor_nonneg` | Clipping respects a nonnegative bound. With `0 ≤ margin < bound` and stake in `[0, 1]`, the betting factor is nonnegative. |
| `componentWealth_append`, `evidence_append` | Appending an input multiplies each component by its e-factor. Evidence is the mean of the updated components. |
| `rejectNull_implies_verdicts`, `rejectNull_implies_window`, `decide_exhausted_iff` | Rejection requires all verdicts, the minimum prefix length and the evidence threshold. Exhaustion occurs exactly when the maximum is reached and the minimum-length/threshold pair fails. |
| `validate_ok_iff_valid` | Executable validation succeeds exactly when the study satisfies `StudySpec.Valid`. |
| `selection_deterministic`, `armOf_ticket_bound`, `allocation_within_floor` | The selection policy reads only the ticket. At propensity `k / 2^53`, tickets below `k` select the candidate arm. A valid adaptive allocation respects its floor on both arms. |
| `acceptedPrefix_append`, `admit_excludes_disjoint`, `arms_from_tickets` | Appending at or beyond the last admission position extends the sorted prefix. The invariant makes admissions and exclusions disjoint. The `armsFromTickets` check ties each recorded arm to its propensity and ticket. |
| `evaluate_cache_eq`, `resume_eq`, `Host.wealthFrom_eq` | A matching length, prefix digest and component count select stored wealth. Equality with replay additionally needs correct stored components. With resolved host rules, wealth uses the latest evaluation if present and replays otherwise. |
| `Store.resume_identity` | For a registered study, a successful resumption returns the latest stored evaluation matching the current prefix length and digest, or uses the supplied identity, which names no evaluation in the store. |
| `evaluation_binds_spec`, `terminal_absorbing` | Under the store invariant, each evaluation refers to a study with its specification digest. At or beyond a terminal evaluation’s prefix length, its decision persists. |
| `Store.Invariant.studiesDistinct`, `Store.Invariant.evaluationIdsDistinct`, `Store.Invariant.evaluationsDistinct`, `Store.Invariant.chargesDistinct` | The store invariant forbids repeated study IDs, evaluation IDs, prefix lengths within a study and study IDs among charges, even for identical rows. |
| `Store.Invariant.step`, `Store.Invariant.evaluation_of_mem` | Each successful transition preserves the invariant. In an invariant store, looking up any stored evaluation by ID returns that evaluation. |
| `Store.Invariant.propensitiesRecorded` | Under the invariant, each recorded propensity lies strictly between zero and one. It equals the rounded fixed propensity for a fixed allocation and respects the floor on both arms for an adaptive allocation. |
| `Store.Invariant.evaluationsVerdicts`, `Store.Invariant.evaluationsDecided`, `rejectNull_has_deciding_evaluation` | Every evaluation records the complete verdict set. The decision function governs evaluations through the terminal prefix. Each stored rejection has a deciding evaluation with matching verdicts in that study. |
| `enrollmentsDense_preserved`, `admissionsScored_preserved`, `valuationFixed_preserved` | Successful store transitions preserve dense enrollments, scored admissions (for the study found by its ID) and the recorded valuation digest. |
| `registered_charged`, `chargesComplete_eq_true_iff` | Every reachable study naming an account has a charge for its registered alpha. Checking every study for this match is equivalent to `Store.ChargesComplete`. |
| `Protocol.ProtocolStep.request`, `Protocol.ProtocolSteps.no_enrollment_after_release`, `Protocol.ProtocolSteps.no_reuse` | Requests advance in source order within a study. Release permanently closes enrollment across the journal, even before any disclosure. |
| `Protocol.release_effect`, `Protocol.finalize_effect`, `Protocol.Facts.deliveryReleased` | Release leaves the backend unchanged. Every finalization requires prior release of the unit. |
| `Protocol.ProtocolStep.sound`, `Protocol.ProtocolSteps.sound`, `Protocol.run_step` | Successful moves preserve the invariant and prior commitments on any sound backend. The certified runner realizes those moves. |
| `Protocol.Indexed.unique`, `Protocol.Extends.allocation` | The commitment log fixes registration cursors and allocation records. Later moves preserve each offer index and input count. |
| `Protocol.admissionsOrdered_eq_true_iff` | The executable check decides whether admissions have dense positions in row order and follow the committed roster. |
| `Protocol.Ordered.exactPrefix`, `Protocol.Ordered.tickets`, `Protocol.Facts.inputs_prefix` | Admitted units, tickets and inputs follow the committed roster exactly for any source realization consistent with the finalized outcomes. |
| `Protocol.readyPrefix_longestPrefix`, `Protocol.delivery_order_independent` | Settlement stops at the first missing input. On a fixed roster, consistent delivery order, batching and duplicates leave final admissions, inputs, component wealths, evidence and fixed-verdict decisions unchanged. |
| `Protocol.ProtocolStep.receipt_sound`, `Protocol.ProtocolStep.receipt_traceRejections` | A returned receipt binds the valuation digest, resolved stake rules, deciding rejection, committed prefix and bounded charge. It witnesses a trace rejection at the requested ID. |
| `InMemory.sound`, `Store.Postgres.sound` | The in-memory runtime satisfies the storage contract over a lawful monad with a ticket source. PostgreSQL satisfies it under `Store.Postgres.Faithful`. |
| `Store.SqlContract.sound`, `Store.Postgres.sound_of_contract`, `Store.SqlContract.enroll_ticket` | Under the per-query contract `Store.SqlContract` on transactions, selects in the order of their `ORDER BY`, inserts and the terminal update, the runtime over a backend of checked queries is a sound storage backend: from a store with the invariant it writes each ordered row at a key beyond the keys stored, where its select reads it back last. PostgreSQL is a sound storage backend under the contract on its generated queries. An enrollment that returns carries the ticket its run drew. |
| `Store.SqlContract.sessionSound`, `ProtocolStore.ProtocolSqlContract.runMove_sound`, `ProtocolStore.ProtocolSqlContract.runMove_enroll_ticket` | Under `Store.SqlContract` the runtime on the session of an open transaction is a sound storage backend. Under `ProtocolStore.ProtocolSqlContract`, the same contract with the protocol’s queries, every run of a protocol move as one transaction, from a state whose store and journal have the protocol invariant, rolls the store and the journal back together or is a `ProtocolStep` on both, and a committed enrollment carries the next ticket of the raw tape. |
| `Storage.Sound.evaluate_rejectNull`, `Storage.Sound.resume_rejectNull`, `Storage.Sound.read_rejectNull` | A rejection returned by evaluation between trace states, resumption at a trace state or a read there, including through the terminal pointer, belongs to the stored study’s trace rejection event. |
| `Storage.Sound.evaluate_rejectNull_of_registered`, `Storage.Sound.resume_rejectNull_of_registered`, `Storage.Sound.read_rejectNull_of_registered` | If the supplied ID is registered when the call starts, the rejection belongs to that ID’s own trace event. The same holds for PostgreSQL under `Store.Postgres.Faithful`. |
| `anytime_typeI_le_trace`, `expected_falseRejections_le_trace` | On a sound trace with aligned inputs and the per-rule nulls, the study’s alpha bounds the outer measure of ever storing a rejection. For a fixed finite family of distinct studies charged to one account in a trace state, a measurable function dominates false rejections and has integral at most the account bound. |
| `Store.Postgres.soundTrace_of_contract`, `Store.Postgres.anytime_typeI_le_trace_of_contract`, `Store.Postgres.expected_falseRejections_le_trace_of_contract` | The trace guarantees hold for the PostgreSQL runtime under `Store.Postgres.Contract`, the per-query contract on its generated queries, without `Store.Postgres.Faithful`. |
| `Store.Json.specOfText?_specToText`, `Store.studyOfRow_studyParams_total` | The JSON text of every specification parses and decodes back to that specification, so the stored columns of a study with a valid specification decode to the study. |
| `Store.sortVerdicts_idempotent`, `Store.evaluationOfRows_evaluationParams` | Sorting verdicts by condition name twice gives the same order. Under the invariant and stored verdict order, decoding the columns of successful evaluation and component parameters recovers the evaluation, including a repeated veto. |

### Certified inference

For every actor strategy, `execTrace_protocolTrace` and `execTrace_fromTape`
certify execution and identify its draws unconditionally. Each statistical
bound applies when the executed trace satisfies its stated hypotheses.
There is no further restriction on actor behavior. The general versions
require a sound backend. The PostgreSQL versions use `Store.Postgres.Faithful`
with the same host. The `ProtocolStore` versions cover every strategy executed
through the persisted protocol on a backend that meets
`ProtocolStore.ProtocolSqlContract`. They also take a
`ProtocolStore.SqlEnvironment`: a function computing a run of each program,
an initial database with the protocol invariant and no eligible commitment,
the source schedule and the raw tape. Portfolio bounds allow dependence
between studies.

| Theorem | Guarantee |
| --- | --- |
| `Protocol.Environment.valid`, `Protocol.run_request_ticket`, `Protocol.execTrace_protocolTrace`, `Protocol.execTrace_fromTape` | Every strategy runs from validated budgets. The runner identifies each eligible enrollment’s raw draw, counting entropy consumed on refusal. |
| `Protocol.execTrace_commitment` | Each new commitment comes from a scheduled enrollment request for the same study and carries the raw ticket at the pre-call cursor. |
| `ProtocolStore.execSqlTrace_protocolTrace`, `ProtocolStore.execSqlTrace_commitment`, `ProtocolStore.execSqlTrace_fromTape` | Under `ProtocolStore.ProtocolSqlContract`, every strategy executed through `runMoveWith` generates a certified trace. Each new commitment carries the raw ticket at the number of tickets the database has drawn before its call, whatever earlier refused and failed moves drew. |
| `ProtocolStore.runSqlStrategy_actor_call`, `ProtocolStore.runSqlStrategy_receipt_mem_protocolRejections` | Under `ProtocolStore.ProtocolSqlContract`, a scheduled actor move whose `runMoveWith` returns a reply is a protocol step with that reply, recorded in the transcript. Every status receipt in the transcript witnesses membership in the rejection event for the ID on that path. |
| `Protocol.run_call`, `Protocol.runStrategy_actor_call` | A successful backend call determines the certified reply, state and seed. A scheduled actor call records that reply in the transcript and retains the new cursor. |
| `Protocol.ProtocolTrace.facts`, `Protocol.ProtocolTrace.soundTrace`, `Protocol.ProtocolTrace.registeredAs` | Success and stuttering preserve the journal and store invariants. One registration per path fixes the study specification. |
| `Protocol.runStrategy_receipt_mem_protocolRejections` | Every successful status receipt in the actor’s history witnesses membership in the rejection event for the ID on that path. |
| `Protocol.ProtocolTrace.protocolRejections_subset` | The stored event covers every certified rejection receipt at the requested ID. |
| `Protocol.FreshDraws.supply`, `Protocol.FreshDraws.missing`, `Protocol.FreshDraws.scores`, `Protocol.thinning_uniformTickets` | Predictable selection and fresh padding preserve uniformity and independence from the past and both potential scores, even after stopping. |
| `Protocol.SourceModel.release`, `Protocol.SourceModel.delivery`, `Protocol.SourceModel.no_enrollment` | Under release before exposure and faithful delivery, exposed units cannot enroll in any study sharing the journal. |
| `Protocol.SUTVA.release`, `Protocol.SUTVA.delivered`, `Protocol.SUTVA.stable`, `Protocol.SUTVA.sourceModel` | Consistency and non-interference across overlapping assignments give the source model for assigned outcomes under the release rule. |
| `Protocol.ProtocolTrace.aligned`, `Protocol.ProtocolTrace.ticketsAligned` | The roster and Nature give input alignment. The roster and entropy log give ticket alignment. |
| `Protocol.Registration.Setup.indexed`, `Protocol.Registration.Setup.active`, `Protocol.Registration.Setup.initial`, `Protocol.Registration.Setup.event`, `Protocol.Registration.Setup.predictable`, `Protocol.Registration.Setup.fixed` | The slot indexes a registration when active. Truth implies activity. Registration information lies in the initial filtration, reveals truth and level, and the specification is fixed on truth. |
| `Protocol.Registration.Null.of_rules`, `Protocol.Registration.Null.of_score`, `Protocol.Registration.Null.of_paired`, `Protocol.Registration.Null.of_direct` | For a slot with this setup and consistent source, the component, score, paired difference or direct e-factor null yields the registration null, including conditional drift. |
| `Protocol.Registration.Null.of_assigned`, `Protocol.Registration.Null.of_assigned_sharp` | For an assigned slot, the tape log, randomization and SUTVA give the registration null under the counterfactual or sharp null. |
| `Protocol.Registration.Null.indexed`, `Protocol.Registration.Null.active`, `Protocol.Registration.Null.initial`, `Protocol.Registration.Null.event`, `Protocol.Registration.Null.predictable` | Registration fixes the measurable true-null event and adaptive level. Active slots index actual registrations. |
| `Protocol.Registration.Null.source`, `Protocol.Registration.Null.nonneg`, `Protocol.Registration.Null.adapted`, `Protocol.Registration.Null.integrable`, `Protocol.Registration.Null.drift` | The adaptive null concerns the registered mixture on completed outcomes and requires consistent deliveries on the true-null event. |
| `Protocol.Portfolio.account`, `Protocol.Portfolio.distinct`, `Protocol.Portfolio.belongs`, `sum_alpha_le_bound`, `Protocol.ProtocolTrace.spent_le` | Charges of distinct active studies on one initial account bound the pathwise sum of adaptive levels, even over an unbounded horizon. |
| `Protocol.certified_anytime_typeI_le`, `InMemory.certified_anytime_typeI_le`, `Store.Postgres.certified_anytime_typeI_le` | Under the component e-factor nulls, the study’s alpha bounds the outer measure of ever storing or returning a certified rejection. |
| `Protocol.certified_anytime_typeI_le_score`, `InMemory.certified_anytime_typeI_le_score`, `Store.Postgres.certified_anytime_typeI_le_score` | The scored bound uses the conditional null on clipped authoritative valuations. |
| `Protocol.certified_anytime_typeI_le_paired`, `InMemory.certified_anytime_typeI_le_paired`, `Store.Postgres.certified_anytime_typeI_le_paired` | The paired bound uses the clipped difference of separately clipped arm valuations. |
| `Protocol.certified_anytime_typeI_le_direct`, `InMemory.certified_anytime_typeI_le_direct`, `Store.Postgres.certified_anytime_typeI_le_direct` | The direct bound uses the e-factor null on raw authoritative valuations. |
| `Protocol.certified_anytime_typeI_le_assigned`, `InMemory.certified_anytime_typeI_le_assigned`, `Store.Postgres.certified_anytime_typeI_le_assigned` | The assigned bound follows from conditional non-interference, predictable propensities, fresh draws and the counterfactual null on potential scores. |
| `Protocol.certified_anytime_typeI_le_assigned_sharp`, `InMemory.certified_anytime_typeI_le_assigned_sharp`, `Store.Postgres.certified_anytime_typeI_le_assigned_sharp` | With a nonnegative margin, equal clipped potential scores and their measurability suffice for the counterfactual null in the assigned bound. |
| `Protocol.certified_anytime_typeI_le_cond`, `InMemory.certified_anytime_typeI_le_cond`, `Store.Postgres.certified_anytime_typeI_le_cond` | The outer measure of rejection on the registration-measurable true-null event is at most the integral of the adaptive level over that event. |
| `Protocol.certified_expected_falseRejections_le`, `InMemory.certified_expected_falseRejections_le`, `Store.Postgres.certified_expected_falseRejections_le` | For a countable portfolio, the account bounds the lower integral of the distinct false-rejection count, even for nonmeasurable rejection events. |
| `Protocol.certified_familywise_error_le`, `InMemory.certified_familywise_error_le`, `Store.Postgres.certified_familywise_error_le` | For a countable portfolio, the account bounds the outer measure of at least one certified false rejection, even for nonmeasurable rejection events. |
| `ProtocolStore.certified_anytime_typeI_le`, `ProtocolStore.certified_anytime_typeI_le_assigned_sharp`, `ProtocolStore.certified_expected_falseRejections_le`, `ProtocolStore.certified_familywise_error_le` | Each of the nine certified bounds holds on the executed trace `ProtocolStore.execSqlTrace` of every strategy under `ProtocolStore.ProtocolSqlContract`. The assigned versions need no separate draw log. |

### Application and assurance

The experiments application has its own assurance target.

| Application theorem | Guarantee |
| --- | --- |
| `Experiments.outcome_order_independent` | For a fixed enrollment history, successful deliveries of the same finalized outcomes in any order or batch grouping, including repeats, produce the same positioned admissions, component wealths, exact evidence, decision and first stopping prefix. [Statement](apps/experiments/OrderIndependence.lean) |

Layer and facade axiom checks enumerate public theorems, including proof
fields, and restrict dependencies to `propext`, `Classical.choice` and
`Quot.sound`. Exact-mode assurance also scans the package's generated
declarations. The Store, ProtocolStore, facade and experiments checks enumerate the
PostgreSQL client's native ASCII CString scanner and its Lean runtime headers
alongside the TLS libraries from BearSSL, Fiat Cryptography, HACL* and
mlkem-native. [Store assurance](lean/Savi/Store/BUILD.bazel)

## PostgreSQL persistence

The Store layer uses `SaviDb`, generated by lean-pgx from the ordered
migrations and checked queries. Attach an idle raw connection once with
`Store.attach`, use the returned `Store.Conn` and close it with `Conn.close`.
Copies share a permit held through commit or rollback. Row locks serialize
writers on separate connections. If registrations race for the same study ID,
the losing insert returns `.refused .duplicateStudy` before writing a charge.
Low-level queries use a `Store.Session`
inside its `withSession` or `transaction` callback. Runtime operations,
`check`, `checkSql` and `createBudget` acquire the permit themselves.

| Table | Contract | Enforcement or validation |
| --- | --- | --- |
| Studies | Specification digest, immutable study identity and terminal reference | `studies_forward_once`, foreign keys and `check_specification_digests_recorded.sql`. `check_evaluations_absorbing.sql` checks later decisions. |
| Enrollments | Dense ordinals, distinct units, selection, arm and propensity | Keys and the arm/propensity trigger bind the recorded values. Checks verify the ticket, exact grid, fixed allocation or adaptive floor. Exogeneity remains a modeling assumption. |
| Scores | One score per unit and arm, bounded scores, registered valuation digest | Unique key and enrollment foreign key. `check_scores_bounded.sql` and `check_valuation_fixed.sql` verify values and digests. The host supplies the function identified by the digest. |
| Admissions and exclusions | Dense accepted prefix, complete inputs, admitted and excluded units disjoint | Keys and foreign keys, plus `check_admissions_dense.sql`, `check_admissions_scored.sql`, `check_inputs_complete.sql` and `check_admitted_not_excluded.sql`. |
| Evaluations and components | Globally unique evaluation IDs, prefix length and digest, evidence mean, constant-grid wealth, dense component indices | The primary key protects writes. Rebuilds check `select_evaluation_id.sql` across all studies. `check_evaluations_sound.sql` supplies the rows for exact Lean replay. Component keys, the index check and loader enforce the component representation. |
| Evaluations and verdicts | Complete verdicts, recomputed decisions through the terminal prefix, absorbing terminal decision | `check_evaluations_decided.sql` and `check_evaluations_absorbing.sql`. |
| Error budgets and charges | One charge per budgeted study, account identities and bounds, total charges within the account limit | Registration locks the account and enforces its bound. Unique and foreign keys constrain charges. `check_budgets_distinct.sql` and `check_budgets_nonneg.sql` check accounts. `check_charges_complete.sql` checks the study’s account and exact alpha. |

For the stronger protocol order check, use `Store.checkAdmissionsOrdered` on
loaded rows or `Store.checkAdmissionsOrderedSql` with the [violation query](sql/queries/check_admissions_ordered.sql).
Both are separate from the eighteen checks in the unrestricted runtime report.

The certified protocol keeps its journal in the `protocol_*` tables of
[0014_protocol.sql](sql/migrations/0014_protocol.sql): offers, releases,
registered studies with their pause flags, allocations, the commitment log
and finalized outcomes. Every writing move locks the single row of
`protocol_lock` first and writes its journal rows in the transaction that
writes its runtime rows. Update triggers keep the journal append-only apart
from the pause flag. `ProtocolStore.PostgresProtocol.checkProtocol` and
`checkProtocolSql` evaluate twelve predicates of a stored journal, on loaded
rows and through one violation query each.

All six stored rational pairs require integer numerators and positive integer
denominators. The writer checks PostgreSQL’s numeric range before binding
parameters. When audit arithmetic exceeds that range, `checkSql` uses the exact
Lean predicates in the same snapshot. The update triggers preserve study fields,
including the stored JSONB text of the specification, and append-only rows.
Deletion and truncation require separate access controls.

To upgrade a database with migrations 0001–0013 already installed, execute
only the `CREATE OR REPLACE FUNCTION savi.studies_forward_once()` statement
in [0012_triggers.sql](sql/migrations/0012_triggers.sql). The existing trigger
uses the updated function. This prevents future representation changes and
leaves existing rows untouched. Then apply
[0014_protocol.sql](sql/migrations/0014_protocol.sql), which adds the
protocol tables, inserts the single row of `protocol_lock` and creates the
protocol’s trigger functions and triggers. It changes no existing table.
[Schema](sql/migrations) · [Queries](sql/queries) · [Persistence qualifications](docs/deviations.md#postgresql-persistence)

## License

Copyright 2026 Bill Peterson. Licensed under Apache-2.0.
[License](LICENSE) · [Notice](NOTICE)
