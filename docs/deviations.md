# Deviations

Mathematical qualifications and operational limits of the library. The
linked declarations give the precise statements. See the
[complete public theorem inventory](theorems.md).

## Mathematics and modeling assumptions

1. **Assigned bets use the weighted score's range.** `efactor` bets on
   `ipwScore bound arm p d` against `bound / min p (1 - p)` for
   `0 < p < 1`. Betting against the raw bound can violate the e-factor
   null: `betFactor_ipwScore_counterexample` gives expected factor `3/2`
   for that construction and `1` for `efactor`, with bound `1`, margin
   `0`, stake `1`, propensity `3/4` and score `1` on both arms.
   See [Core/Bet.lean](../lean/Savi/Core/Bet.lean).

2. **Paired scores are clipped twice.** `pairedScore` is the raw
   candidate score minus the raw baseline score. `clippedPairedScore`
   computes the runtime input `D = clip bound c - clip bound b`, whose
   range is `[-2 * bound, 2 * bound]` for a nonnegative bound. The bet uses
   `clip bound D`. With bound `2`, candidate score `3` and baseline score
   `1`, the raw difference is `2` and the stored difference is `1`.
   `anytime_typeI_le_paired` assumes `ScoreNull` on this stored difference:
   its conditional-mean bound concerns `clip bound D`. A bound on the
   mean of `D` alone does not imply it. For bound `1`, a difference `-2`
   with probability `2/5` and `1` with probability `3/5` has mean `-1/5`
   but clipped mean `1/5`.
   See [Spec/Host.lean](../lean/Savi/Spec/Host.lean),
   [Runtime/Store.lean](../lean/Savi/Runtime/Store.lean) and
   [Theory/Anytime.lean](../lean/Savi/Theory/Anytime.lean).

3. **Nulls are assumptions on processes.** `EFactorNull` requires
   nonnegativity, a finite upper bound at each step, measurability at
   admission and conditional expectation at most one. Integrable but
   unbounded direct e-factors are outside this statement, although the
   runtime accepts any nonnegative rational direct input. `ScoreNull`
   bounds the conditional mean of the clipped score; `CounterfactualNull`
   bounds the conditional mean of the difference of the two arms' clipped
   scores. `ObservedAssignedNull` bounds the conditional mean of the
   inverse-propensity-weighted clipped score given the observed past.
   This bound can hold vacuously because Mathlib sets `condExp` to zero
   for nonintegrable scores. For a valid assigned study, clipping and
   the two-sided floor `0 < f ≤ p ≤ 1 - f` bound the weighted score’s
   magnitude by `bound / f`, giving integrability under a finite measure.
   The e-factor proof also uses stakes in `[0, 1]`.
   Stored rows cannot establish these distributional assumptions.
   The anytime guarantees require a probability measure.
   See [Theory/Basic.lean](../lean/Savi/Theory/Basic.lean) and
   [Theory/EFactor.lean](../lean/Savi/Theory/EFactor.lean).

4. **Assignment exogeneity is conditional on the past and both scores.**
   `AssignmentExogenous` requires the next candidate-arm indicator to have
   conditional expectation equal to the recorded propensity given
   `pastAndScores`. Its `scores_le` field requires this conditioning
   σ-algebra to lie within the ambient measurable space at every step.
   The propensity is measurable before admission and the arm at admission.
   Under a positive floor, the next arm cannot
   already be measurable in the past
   (`Theory.assignmentExogenous_not_predictable`).
   `AssignmentExogenous_of_uniformTickets` derives exogeneity from uniform
   tickets independent of that past and both scores, with the stated
   measurability, grid and arm-rule hypotheses. `armsFromTickets` and
   `propensitiesOnGrid` check recorded arithmetic, not ticket independence
   or uniformity. Enrollment before scoring does not establish exogeneity
   in admission order. Arm-dependent latency or attrition can make admission
   in outcome-completion order violate the assumption. The host must justify
   exogeneity in admission order and supply the score of the recorded arm’s
   outcome. See [Theory/Tickets.lean](../lean/Savi/Theory/Tickets.lean).

   Trace bounds require `Aligned` inputs and a null valid in admission
   order. With ten independent fair signs, unrestricted `Runtime` can
   score all ten and admit up to five positive scores. At `alpha = 1/20`
   the [exhaustive test](../lean/Savi/Runtime/Test/RuntimeTest.lean)
   verifies a rejection rate of `638/1024`.

5. **Propensities are rounded to the ticket grid.** With `N = 2^53`,
   `propensity` returns `k / N`, clamping `k` to `[1, N - 1]`. Fixed
   allocation `c` uses `ceil(c * N)` before clamping, so the result can be
   below `c` near `1`. For fixed allocations, `propensitiesOnGrid` checks
   the grid counts that give the two-sided floor `1 / N`.
   `propensitiesWithinFloor` also checks that each recorded fixed propensity
   equals the registered allocation’s rounded and clamped count divided by `N`.
   Adaptive allocation uses the nearest integer to
   `e / (1 + e) * N`, ties upward, clamped first to
   `[ceil(f * N), floor((1 - f) * N)]`. `allocation_within_floor` requires
   `StudySpec.Valid`. Valid assigned studies require `Selection.all`;
   allocations registered under `scored` or `direct` are unused.
   See [Spec/Assign.lean](../lean/Savi/Spec/Assign.lean),
   [Spec/Study.lean](../lean/Savi/Spec/Study.lean) and
   [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean).

6. **Predictable policies need the stake-rule forms of the theorems.**
   `componentWealthWith` applies each rule to the accepted prefix before
   the next step; `evidenceWith_const` identifies the constant-rule case
   with grid evaluation. A predictable policy's `components` and `rules`
   accessors are empty; its actual rules come from the host. Registration
   checks a matching digest and a nonempty list. Each host rule returns
   a `Stake` carrying proofs that its value lies in `[0, 1]`.
   `Host.rules?_mem_bounds` supplies the range hypothesis of the scored,
   paired and assigned specializations of `anytime_typeI_le_rules` for
   every rule resolved by the runtime. Runtime callers use the stored
   clipped scores to form the accepted prefix on which each rule acts.
   The direct specialization assumes the host's e-factor null.
   See [Spec/Host.lean](../lean/Savi/Spec/Host.lean),
   [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean) and
   [Theory/Anytime.lean](../lean/Savi/Theory/Anytime.lean).

7. **Crossing bounds concern evidence, not rejection time.**
   `crossingIndex` is the first threshold crossing up to `maxAdmitted`,
   returning `maxAdmitted` if none occurs. It includes crossings below
   `minAdmitted` and ignores verdicts. On a probability space,
   `crossingIndex_expectation_le` requires a valid scored or paired study,
   measurable scores, a conditional lower drift bound on their clipped
   values and a grid component with stake at most `1/2` and
   positive `growthRate`. `notCrossed_by_max_le` additionally requires
   `StandardBorelSpace Ω` and
   `2 * log(K / alpha) ≤ maxAdmitted * growthRate`, where `K` is the grid
   size. For paired studies the score process is the difference of the
   clipped arm scores.
   See [Theory/Crossing.lean](../lean/Savi/Theory/Crossing.lean) and
   [Theory/Exhaustion.lean](../lean/Savi/Theory/Exhaustion.lean).

8. **Error-budget bounds use measurable domination.**
   For arbitrary verdicts, the rejection event in `anytime_typeI_le` and
   `anytime_typeI_le_rules` may be non-measurable. Its outer measure is
   bounded by the probability of the measurable threshold-crossing event.
   `expected_falseRejections_le` bounds a measurable function dominating
   the false-rejection count for a finite list of valid studies under the
   per-component nulls. Verdict processes need not be measurable, so the
   count need not have an ordinary expectation; the Bochner-integral
   corollary requires measurability of the events that the verdicts hold.
   `expected_falseRejections_le_rules` covers each study's actual rules,
   including predictable policies. A predictable study with positive alpha
   contributes zero to the constant-grid count because the empty grid's
   evidence is zero and its threshold is positive. The adaptive bounds in
   Theory require measurable rejections, levels and true-null events measurable
   at registration, conditional validity there and a pathwise budget.
   Charging an account establishes neither a null nor conditional validity.
   See [Theory/Anytime.lean](../lean/Savi/Theory/Anytime.lean) and
   [Theory/Adaptive.lean](../lean/Savi/Theory/Adaptive.lean).

## Runtime

9. **Digests do not verify host functions.** `valuationFixed` compares the
   stored score digest with the specification's `scoreDigest`. That
   digest identifying the same valuation across calls and restarts is a
   modeling assumption, as is a predictable policy's digest identifying
   the same stake rules. The functions are not stored.
   See [Runtime/Checks.lean](../lean/Savi/Runtime/Checks.lean).

10. **Cache keys do not establish cached wealth.** `evaluate_cache_eq` and
    `resume_eq` show that matching length, prefix digest and component
    count select the cached path. Agreement with replay additionally
    requires the cached components to equal evaluation of the claimed
    prefix. `prefixWealth_eq_evaluate` and `resume_components_eq` derive
    that equality from `Store.Invariant` for constant grids.
    `Store.HostSound` requires correct components under all rules the host
    resolves. It does not certify how the host selects or observes outcomes.
    `evaluationsSound` checks prefix length and digest and the mean of the
    components for all policies, but recomputes components only for
    constant grids. See [Runtime/Evaluate.lean](../lean/Savi/Runtime/Evaluate.lean)
    and [Runtime/Invariant.lean](../lean/Savi/Runtime/Invariant.lean).

11. **Hash equality is not a proof of input equality.** `digest` and
    `specificationDigest` use SHA-256 over the canonical encoding. The
    encodings of input lists and specifications are injective
    (`Canonical.inputs_injective` and `Canonical.studySpec_injective`).
    `sha256_size` proves the output size. Treating matching digests as
    identifying the same data relies on the absence of collisions among
    the data in use.
    See [Runtime/Canonical.lean](../lean/Savi/Runtime/Canonical.lean) and
    [Runtime/Digest.lean](../lean/Savi/Runtime/Digest.lean).

12. **Runtime identity is a version string.** `runtimeDigest` hashes
    `runtimeVersion`, not a compiled binary. Different builds with the
    same string have the same digest. `Store.Invariant.evaluationsRuntime`
    requires every evaluation to carry the current digest; the loader and
    shipped checks do not require this. The runtime refuses a second
    evaluation at the same prefix length, while the database's unique key
    also includes `runtime_digest` and permits such rows with different
    digests. See [Runtime/Digest.lean](../lean/Savi/Runtime/Digest.lean),
    [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean) and
    [0007_evaluations.sql](../sql/migrations/0007_evaluations.sql).

13. **Terminal decisions are absorbing.** Enrollment, scoring and admission
    continue after a terminal decision. Evaluation at a longer prefix
    computes current evidence and stores the submitted verdicts, but
    repeats the terminal decision. A veto cannot be reversed by later
    verdicts. `rejectNull_implies_verdicts` applies to a decision computed
    from that row's own evidence and verdicts, not a repeated decision.
    `evaluationsDecided` recomputes every decision through the terminal
    prefix and requires the pointer to name a deciding row of the study.
    It checks the verdict names against the registered conditions on every
    row, including repetitions. Under the invariant,
    `rejectNull_has_deciding_evaluation` gives a row whose complete set of
    verdicts, prefix length and evidence yield the rejection. See
    [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean) and
    [Runtime/Checks.lean](../lean/Savi/Runtime/Checks.lean).

14. **Exclusion timing follows the available data.** Enrollment-scope
    exclusions run during `enroll`, since enrollment data is not stored.
    Baseline-scope exclusions run during `admit` for paired studies only
    after both scores are complete; the rule reads the stored clipped
    baseline score. Both paths require a rule registered with that scope.
    Re-admitting an excluded unit reports its stored rule without writing;
    re-admitting an admitted unit returns `alreadyAdmitted`. Scoring and
    admission require selection, and evaluation requires every registered
    condition exactly once. See [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean).

15. **Resumption does not make a fresh decision.** `resume` returns the
    latest stored evaluation if its length and digest match the current
    prefix. A hit ignores the drawn identity. Otherwise `resume` rebuilds
    an evaluation, using the latest verdicts if available and returning
    the terminal decision or `continue`. It refuses `duplicateEvaluation`
    if the drawn identity already names a stored evaluation in any study
    (`Store.resume_identity`). PostgreSQL checks this in the same snapshot
    with [select_evaluation_id.sql](../sql/queries/select_evaluation_id.sql).
    A rebuild neither stores a row nor reserves its identity for future
    draws. On a trace of a sound backend, rejections returned by `resume`
    or `read` at a trace state, including through the terminal pointer,
    belong to `traceRejections` at the stored study key. For `evaluate`
    both states of the run must be on the trace. The backend may
    canonicalize external UUID aliases. If the supplied ID is registered
    at the start of the run, `Storage.Sound.keyFixed` guarantees that
    the rejection belongs to that ID's own event.
    See [Runtime/Ops.lean](../lean/Savi/Runtime/Ops.lean) and
    [Soundness.lean](../lean/Savi/Soundness.lean).

16. **The report checks only part of the store invariant.**
    `Store.Invariant.initial` requires distinct budget identities and
    nonnegative bounds. `createBudget` accepts zero and rejects negative
    bounds before insertion. `Store.Invariant.step` preserves the invariant
    across successful pure transitions. The invariant requires `List.Nodup`
    on study IDs, global evaluation IDs, each study’s evaluated prefix lengths
    and the study IDs of budget charges. Merely requiring equal keys to imply
    equal rows would allow two copies of a charge, both counted by `Store.charged`.
    Passing all eighteen checks does not establish the invariant.
    `chargesComplete` checks that a study naming an account has a charge
    to it for the registered alpha. This separate property,
    `Store.ChargesComplete`, holds initially and each step preserves it.
    The report does not check for extra charges, total spending above the
    account bound or mismatched evaluation runtime digests. `register`
    enforces the charge bound on its write path. An assigned input also
    needs its enrollment's arm and propensity, so `inputsComplete` is
    needed alongside `admissionsScored`.
    See [Runtime/Invariant.lean](../lean/Savi/Runtime/Invariant.lean)
    and [Store/Check.lean](../lean/Savi/Store/Check.lean).

## Certified protocol

**The authority and source are trusted.** The host fixes valuation and stake rules
for the entire history. Each registration must resolve its rules and name the
active valuation digest. For both inspection and submission, receipt validity
requires the deciding components to agree with replay under those rules. The host must keep the journal,
backend, generator state and trusted moves outside the actor interface.
Source identity, accurate data and the scientific meaning of an outcome remain
modeling assumptions.

**Release closes intake across studies.** The source offers each unit once.
During intake several studies can enroll it and no arm can be finalized.
`TrustedMove.release` permanently closes enrollment for that unit in every
study sharing the journal. Repeating it has no effect. Eligible prior
enrollments can then receive outcomes at any time. If the first delivery
closed intake, early losses could leave only winners eligible for a later study.
The host must release before exposure, independently of the unit’s outcome
and its arrival time, and keep one continuing journal with stable unit IDs.
The protocol enforces move order. It cannot verify real-world exposure timing
or prevent a host from rolling back the journal.

Each study starts at the next unused offer index at registration. Requests
must match the exact offered data and advance strictly in source order,
including after an exclusion, a failed selection or a pause. Pausing leaves
settlement enabled. The append-only commitment log fixes the registration
cursor and each allocation’s offer index, input count and delivery count.
The study index is checked against this log. These observations are outside
the persisted runtime rows. `Savi.ProtocolStore` persists them in the
protocol tables.

**Order is determined at enrollment.** Certified registration requires a budget
and permits only enrollment exclusions. Each selected, unexcluded unit commits
at enrollment. Its allocation record uses the length of the admitted input
prefix at that instant. A missing outcome can block the entire suffix
indefinitely. An assigned delivery must name the recorded arm. Runtime stores
that score in its single unlabelled slot. Paired delivery uses two independent
keys and clips each arm separately. A repeated key leaves the first outcome
unchanged, even on a conflicting resend. The order theorem assumes consistent
deliveries from one realization. It compares histories with the same initial
roster and evaluation history, arbitrary settlements between deliveries and
one final settlement. Decision equality uses the same recorded verdict list,
including its order. The backend may reorder submitted verdicts, which can
affect the order of failing names in a veto. Interleaving new allocations
or verdict submissions can change future assignments or the terminal decision.

**Finite deterministic examples.** In the [protocol test](../lean/Savi/Protocol/Test/ProtocolTest.lean)
the first five positive deliveries of the unrestricted counterexample can
cause early rejection only on the 32 sign vectors beginning with five wins.
In a separate branch, after all ten deliveries, admissions and evaluation
results match natural delivery for all 1024 vectors.

In the two-study test both studies register before the first offer at
`α = 1/20`. Evaluating the first study after each delivery reveals the sign
through its prefix digest. Release blocks all 5,120 requests for revealed
winners. In a second schedule, losses arrive first and the actor requests
every unit before wins arrive. Closing intake on delivery would yield 638
rejections in 1,024 histories. Release blocks all 10,240 requests. Both
schedules give zero second-study enrollments and rejections. With all ten
units enrolled in both studies before release and the same early losses,
evaluating the second study at five and ten admissions gives 32 rejections.

These counts concern specific evaluation schedules. Uniformity and independence
of tickets, predictability, measurability and the null for the committed process still
require a probabilistic model. The deterministic prefix results supply
the finite observations needed to relate that model to the runtime trace.

**Only successful operations advance a certified history.** `CertifiedState.initial`
validates budgets. `CertifiedState.run` accepts only a state certified for the
same authority. A refusal returns no new protocol state and retains consumed
entropy. The general `Storage.Sound` contract permits a failed call to change
storage by one operation. A persistent implementation must synchronize journal
changes with backend writes and reconcile failures before continuing.
`Savi.Protocol` has no database schema. `Savi.ProtocolStore` persists the
journal beside the store and commits the rows of both in one transaction, so
a refusal or a failure rolls both back
([PostgreSQL persistence](#postgresql-persistence), item 23). `issueReceipt` extracts a reference
from stored rows. The validity proof requires the protocol invariant under the
active authority. Digests are neither signatures nor evidence of source authenticity. The [facade test](../lean/Test/FacadeAxiomsTest.lean)
checks that the protocol’s existential rejection witness inhabits the
measure-theoretic trace event directly.

## Certified inference

**Actor and source.** In [ProtocolSoundness](../lean/Savi/ProtocolSoundness.lean),
`ActorStrategy` sees a transcript of its requests, replies and refusals across
studies, its passes, accepted offers with pre-outcome data, and releases. It
has no access to the journal, unfinalized outcomes or future tickets. A
private seed can be fixed in the strategy. Every strategy may refuse to act,
change studies, repeat requests or stop. The trusted environment controls
source turns and the initial accounts. It must keep the schedule and offer
data free of unauthorized disclosures.

`Environment.valid` validates the initial accounts. For every actor strategy,
`execTrace_protocolTrace` and `execTrace_fromTape` certify the trace and
identify its actual draws unconditionally. The statistical bounds apply to
each strategy whose execution satisfies the stated source, entropy and
scientific hypotheses. No extra behavioral assumption applies to the actor.
`run_call` and `runStrategy_actor_call` relate a successful backend call to
the certified state, reply, transcript and cursor. The interpreter retains
the advanced generator even on refusal.
`ProtocolTrace.facts` and `ProtocolTrace.soundTrace` project certified histories
to the journal and runtime guarantees. `protocolRejections` includes all
stored rejections and all status receipts possible between adjacent states,
including inspections leaving the state unchanged.
`runStrategy_receipt_mem_protocolRejections` includes every such receipt
in the actor’s history. `ProtocolTrace.protocolRejections_subset` places
each one in the stored event at the ID on that path. For an execution
through `runMoveWith` on a backend that meets `ProtocolSqlContract`,
`ProtocolStore.runSqlStrategy_actor_call` relates a scheduled actor move
whose run returns a reply to the step, the database the run leaves and the
transcript, and `ProtocolStore.runSqlStrategy_receipt_mem_protocolRejections`
includes every receipt in the transcript.

**Exposure and consistency.** `SourceModel.release` requires the source to
close intake globally before exposure, including side channels and information
revealed by other studies. `SourceModel.delivery` requires every finalized
outcome to have been exposed and to agree with Nature at its source arm.
`SourceModel.no_enrollment` rules out every subsequent successful enrollment
of that unit. Timing and consistency with real-world outcomes require source
discipline. A store can check only the recorded history.

For an assigned study, `SUTVA.release` imposes the same exposure rule.
`SUTVA.delivered` identifies the delivered response under the recorded arm
and the unit’s actual assignments in other studies. `SUTVA.stable` is
conditional non-interference. Holding the realization and focal arm fixed,
varying the assignments in overlapping studies leaves the response unchanged.
`SUTVA.sourceModel` then identifies that response with the potential outcome
in isolation. An intervention in another study that changes this unit’s
response can invalidate the assigned guarantee even with a perfect journal.

**Identity and order.** Single-study bounds follow an ID chosen as a
function of the path. A deterministic ID is a constant function. With
independent uniform draws, a given version-4 UUID has probability `2⁻¹²²`
per attempted registration. Bounding rejection for that fixed UUID alone
can say very little about the study actually registered. The
[infinite-tape example](../lean/Test/ProtocolSoundnessTest.lean) follows the
UUID drawn at positions 3–5 on every path. Intake either uses draw 9 or
stops, each with probability one half. Both potential scores equal one.
On an enrolled path the candidate arm reaches the rejection threshold
and yields a receipt. The baseline arm does not.

`RegisteredAs` identifies the specification wherever the selected ID is
present. `ProtocolTrace.registeredAs` derives this from one observation on
each path. The scientific and timing hypotheses concern the selected
process itself. They need not hold after selection based on favorable
outcomes, even if they hold separately for each fixed ID.

Eligible enrollments enter the roster at commitment, even if their
outcomes are never delivered. Nature
supplies latent outcomes for missing roster positions. `ProtocolTrace.aligned`
derives the admitted prefixes from this single process. No eventual delivery,
settlement or infinite stream of enrollments is needed.

The conditional null must hold in this order, including the effects of
offer selection, earlier replies and stopping. A population average alone
does not establish it. The general bound uses a conditional e-factor null
for each resolved rule. For scored studies the conditional mean of the
clipped valuation is at most the margin. Direct studies use the raw
valuation as the e-factor. The `paired` design clips each arm before
subtracting and clips the difference again. The `assigned` design
uses inverse propensity weighting of the observed clipped score to target
the difference of clipped potential scores. Neither generally targets
the raw difference. Under the assigned sharp null the clipped scores
coincide and the margin is nonnegative. The nulls’ measurability
requirements apply throughout, including to latent positions.

**Entropy.** `run_request_ticket` identifies the ticket consumed by a
successful enrollment. `execTrace_commitment` traces a new commitment to
the scheduled request for its study and the draw at the pre-call cursor.
`execTrace_fromTape` uses this cursor for each eligible commitment.
UUID draws, refused calls, other studies,
unselected units and enrollment exclusions need no adjustment to that
cursor. For a general backend, `FromTape` requires an external entropy log
matching each committed ticket and matching absence to a missing commitment.
`ProtocolTrace.ticketsAligned` transports that identification to admission
positions. The PostgreSQL results require `Postgres.Faithful` with the
authority’s host. Faithfulness supplies storage soundness. Under
`SqlContract`, `SqlContract.enroll_ticket` identifies the ticket of each
returned enrollment with the draw of its run; `FromTape` for a trace of the
PostgreSQL runtime alone remains a hypothesis, with the synchronized journal
a separate obligation. For the protocol over the store,
`ProtocolStore.execSqlTrace_fromTape` proves `FromTape` for every strategy
executed through `runMoveWith` on a backend that meets
`ProtocolSqlContract`: `sqlDrawIndex` is the number of tickets drawn before
the committing call, read from the entropy of the database that call starts
from. The contract fixes the raw tape (`rawFixed`) and the ticket of each
draw (`drawKeeps`). It does not state the entropy a transaction leaves when
it rolls back or reads a snapshot: `commitKeeps` restores the store and the
tables and is silent on the tickets the body drew, and `snapshotKeeps`
states the tables alone. That a refused or failed move keeps the tickets it
drew consumed is a property of the backend’s `TicketSource` and of the
states `SqlEnvironment.exec` computes. Neither the contract nor SQL
`ROLLBACK` enforces it. In `PostgresProtocol.runMove` the tickets come from
the host’s `draw`, outside the transaction, and the emulator keeps the count
of a rolled-back body. The identification of each committed ticket holds
whatever earlier moves left. The entropy law and the source assumptions
remain separate obligations: freshness of the committed draw for the past,
including what earlier replies revealed, is the hypothesis
`FreshDraws.supply`.

`FreshDraws.supply` requires a common uniform 53-bit law. Each raw draw
is independent of the specified pre-draw information at its index.
This information may include previous draws. On the branch choosing
index `k`, every event in the committed past enlarged
by the two potential scores must be observable in that filtration before
draw `k`. Taking the whole space as the event gives predictability of
selection. This localized inclusion also prevents the committed filtration
from already revealing the chosen draw. Selection by testing the very
ticket being retained can bias its law. Valid assigned studies use
`Selection.all`. The allocation-prefix propensity must be predictable
and each completed ticket observable by the next commitment time.

`FreshDraws.missing` makes absence known in the completed past.
`FreshDraws.scores` places the enlarged information in the ambient space.
On absence, `Nature.paddingTicket` supplies a latent uniform ticket
independent of that enlarged information. The assigned process uses it
with propensity one half, so the arm remains randomized beyond the roster.
The runner need never compute these latent positions.
`thinning_uniformTickets` sums the disjoint branches for all raw indices
and absence. The ticket grid and recorded arm equation
then give exogenous assignment and the inverse-propensity e-factor null.

**Adaptive levels and accounts.** `Registration.Null.indexed` identifies
each active slot with an actual registration. `Registration.Null.active`
places the true-null event inside activity. Unused slots spend zero.
`Registration.Null.initial`, `Registration.Null.event` and
`Registration.Null.predictable` put registration information in the
initial filtration and make truth and the level measurable there.
`Registration.Null.source` requires agreement with Nature on that event.

The adaptive null concerns the selected study’s actual rule mixture on
completed inputs, set to one initially and outside the true-null event.
`Registration.Null.nonneg`, `Registration.Null.adapted`,
`Registration.Null.integrable` and `Registration.Null.drift` require a
nonnegative, strongly adapted, integrable process with nonpositive
conditional drift. The general registration theorem allows random
specifications under these one-step hypotheses.

`Registration.Setup` collects the indexing and information conditions
and fixes a specification only on the true-null event. Its `indexed`,
`active`, `initial`, `event` and `predictable` fields match those of
`Registration.Null`. Its `fixed` field allows other specifications
outside that event. Given a sound trace, the source model and resolved
rules, `Registration.Null.of_rules`, `of_score`, `of_paired` and `of_direct`
derive all the mixture properties from the corresponding nulls on the
completed process. `Registration.Null.of_assigned` and
`Registration.Null.of_assigned_sharp` also use SUTVA, the draw log and
randomization. These constructions require the design hypotheses on
the full probability space. The mixture restricted to truth plus constant
one on its complement is a supermartingale because truth is known initially.

Conditional Ville bounds the outer measure of rejection intersected with
truth by the integral of the level on truth. The proof uses the measurable
threshold crossing event. Countable subadditivity gives familywise control.
Covering each false-rejection event by a measurable set of equal outer
measure bounds the count’s lower integral, its expectation when measurable.
Neither bound requires measurable rejection events.

`Portfolio.account`, `Portfolio.distinct` and `Portfolio.belongs` identify an
initial account and a countable family of distinct active studies on it.
To count every study on the account, index every registration once.
Each finite set of active studies coexists at some later trace time.
Mandatory funding and charge completeness supply its charges.
`sum_alpha_le_bound` uses the store invariant there and
`ProtocolTrace.spent_le` takes the supremum over finite sets. The resulting
bound is pathwise and needs no independence between studies.

The following bounds share these qualifications. Names in the table are
relative to `Savi`. The supporting declarations above are in `Savi.Protocol`
except for `Savi.sum_alpha_le_bound`.

| Sound backend | Executed strategy | Faithful PostgreSQL backend | Executed strategy over the protocol’s queries |
| --- | --- | --- | --- |
| `Protocol.certified_anytime_typeI_le` | `InMemory.certified_anytime_typeI_le` | `Store.Postgres.certified_anytime_typeI_le` | `ProtocolStore.certified_anytime_typeI_le` |
| `Protocol.certified_anytime_typeI_le_assigned` | `InMemory.certified_anytime_typeI_le_assigned` | `Store.Postgres.certified_anytime_typeI_le_assigned` | `ProtocolStore.certified_anytime_typeI_le_assigned` |
| `Protocol.certified_anytime_typeI_le_assigned_sharp` | `InMemory.certified_anytime_typeI_le_assigned_sharp` | `Store.Postgres.certified_anytime_typeI_le_assigned_sharp` | `ProtocolStore.certified_anytime_typeI_le_assigned_sharp` |
| `Protocol.certified_anytime_typeI_le_cond` | `InMemory.certified_anytime_typeI_le_cond` | `Store.Postgres.certified_anytime_typeI_le_cond` | `ProtocolStore.certified_anytime_typeI_le_cond` |
| `Protocol.certified_anytime_typeI_le_direct` | `InMemory.certified_anytime_typeI_le_direct` | `Store.Postgres.certified_anytime_typeI_le_direct` | `ProtocolStore.certified_anytime_typeI_le_direct` |
| `Protocol.certified_anytime_typeI_le_paired` | `InMemory.certified_anytime_typeI_le_paired` | `Store.Postgres.certified_anytime_typeI_le_paired` | `ProtocolStore.certified_anytime_typeI_le_paired` |
| `Protocol.certified_anytime_typeI_le_score` | `InMemory.certified_anytime_typeI_le_score` | `Store.Postgres.certified_anytime_typeI_le_score` | `ProtocolStore.certified_anytime_typeI_le_score` |
| `Protocol.certified_expected_falseRejections_le` | `InMemory.certified_expected_falseRejections_le` | `Store.Postgres.certified_expected_falseRejections_le` | `ProtocolStore.certified_expected_falseRejections_le` |
| `Protocol.certified_familywise_error_le` | `InMemory.certified_familywise_error_le` | `Store.Postgres.certified_familywise_error_le` | `ProtocolStore.certified_familywise_error_le` |

## PostgreSQL persistence

17. **SQL checks have two evaluation paths.** In the eighteen-field report,
    sixteen queries return violating rows, with an empty result meaning success.
    `check_specification_digests_recorded.sql` and
    `check_evaluations_sound.sql` return data for Lean to check the
    canonical encoding, SHA-256 and exact wealth fold. `check` evaluates
    the Lean predicates on loaded rows; `checkSql` uses the queries.
    SQL intermediate products can exceed the numeric range even when their
    operands fit. On numeric overflow, `checkSql` rolls back to its savepoint
    and evaluates the exact Lean report in the same read-only snapshot.
    Both `check` and the overflow fallback load the charges of the study’s
    account. Live tests exercise agreement between the reports. The loader
    validates stored specifications, which supplies positive alpha and, for
    non-direct designs, a positive score bound.
    Separately, `checkAdmissionsOrdered` and `checkAdmissionsOrderedSql`
    check the protocol’s stronger order obligation. The [order query](../sql/queries/check_admissions_ordered.sql)
    numbers selected, non-excluded enrollments by ordinal and returns
    admissions with a missing or mismatched unit or a gap in positions.
    The loader returns rows in position order. The Lean check also rejects
    unsorted in-memory rows. This check alone cannot establish source history.
    See [Store/Check.lean](../lean/Savi/Store/Check.lean)
    and [Store/Test/LiveRunner.lean](../lean/Savi/Store/Test/LiveRunner.lean).

18. **Persistence reuses the pure transitions.** The PostgreSQL runtime
    loads rows, runs `Savi.Runtime.Ops` and writes the appended rows and
    terminal update. Registration leaves a missing account out of the
    loaded store. The pure transition checks the specification, the host
    and the study identity before it can return `unknownAccount`.
    If another transaction registers the same ID after the lookup,
    [the insert](../sql/queries/insert_study.sql) reports zero inserted
    rows and the writer returns `.refused .duplicateStudy` before charging.
    The inserts of a study and of an
    [evaluation](../sql/queries/insert_evaluation.sql) end in
    `ON CONFLICT (id) DO NOTHING`, because no row lock exists for an
    identity that is not stored yet. An insert that meets an uncommitted
    claim of its identity waits for that transaction. It reports zero rows
    if the claim commits and inserts if it rolls back. Zero rows become
    `.refused .duplicateStudy` or `.refused .duplicateEvaluation`, where a
    unique violation would abort the transaction with a database error.
    The row round trips relate Lean parameters to decoded columns.
    PostgreSQL trace guarantees assume `Postgres.Faithful`, including
    `Storage.Transactional.keyFixed` for registered IDs, snapshot results
    and global freshness of rebuilt evaluation IDs.
    A study load may reorder scores and exclusions.
    `Postgres.sound_of_contract` derives the soundness of the PostgreSQL
    runtime as a storage backend from `Postgres.Contract`, the per-query
    contract `SqlContract` on the generated queries, without assuming
    `Postgres.Faithful`. The theorems stated for a sound storage backend
    apply through it. `SqlContract.sound` is the same result for any
    backend of checked queries. The contract does not yield
    `Storage.Transactional` or `Postgres.Faithful`: a transaction of that
    contract commits from any store, while the writes of the runtime land in
    the order of their keys only from a store with `Store.Invariant`, which
    the contract of a sound backend supplies. The contract is a modeling
    assumption on the database. Runs of database programs compose as those
    of an exception monad. A read-only transaction runs its body on the
    store it began on. A writing transaction rolls back or commits one run
    of its body, with no condition on the store it begins on. Under
    `READ COMMITTED` a body is
    one run on the store it commits to when it takes the row lock of its
    study or of its budget account before it reads, as the writing
    operations of the runtime do. A registration that names no account
    reads only the row of the identity it drew, and
    [the insert](../sql/queries/insert_study.sql) reports a concurrent
    claim of that identity. The contract states atomicity for every body.
    Each select returns the rows stored under the key. Enrollments,
    admissions and evaluations with their components and verdicts come in
    the order of the select’s `ORDER BY`: `ordinal`, `position`,
    `prefix_length, evaluated_at, id`, `component` and
    `condition COLLATE "C"`. An insert into one of these relations is
    required to append its row only when the key of the row lies beyond the
    keys stored, where the `ORDER BY` reads it back last: an ordinal, a
    position or a prefix length greater than those of the study’s rows, a
    component index equal to the count of the evaluation’s components, a
    condition name not before those of the evaluation’s verdicts in
    code-point order. The prefix length is strictly greater because
    [the insert](../sql/queries/insert_evaluation.sql) stamps `evaluated_at`
    with `now()`, the start of the transaction, which does not order the
    evaluations of one prefix length as they are inserted. The runtime
    meets these conditions from a store with `Store.Invariant`: ordinals
    and positions
    are dense, an evaluation under a new identity has a longer prefix than
    the study’s evaluations, components are written by index and verdicts
    are sorted by `sortVerdicts`. Inserts into scores, exclusions and
    charges append without condition, and their selects are compared up to
    order. The key fixes stored and drawn identities. Rows store no failing
    names, so the store is required to be one a load rebuilds
    (`Store.Rebuilt`). The SQL text, the server, its triggers and the wire
    protocol are outside the proof. A [relational emulator](../lean/Test/SqlEmulator.lean)
    of the queries keeps its
    tables in insertion order and sorts each select by the key of its
    `ORDER BY`, components and verdicts within their evaluation, with the
    order of insertion for `evaluated_at`. It meets the contract. In the
    [store test](../lean/Savi/Store/Test/StoreTest.lean) it returns
    rows inserted against the order of their keys sorted, and runs the
    fixtures’ studies through the runtime the PostgreSQL runtime runs.
    The loader rejects malformed representations
    and invalid specifications but does not check the full invariant.
    Before digest verification, the decoder requires exactly one of
    `constantGrid` and `predictable` in the `stakes` object.
    See [Store/Load.lean](../lean/Savi/Store/Load.lean),
    [Store/Write.lean](../lean/Savi/Store/Write.lean),
    [Store/RoundTrip.lean](../lean/Savi/Store/RoundTrip.lean),
    [Store/Storage.lean](../lean/Savi/Store/Storage.lean),
    [Store/SqlOps.lean](../lean/Savi/Store/SqlOps.lean),
    [Store/SqlSoundness.lean](../lean/Savi/Store/SqlSoundness.lean) and
    [Store/Postgres.lean](../lean/Savi/Store/Postgres.lean).

19. **Update triggers do not prevent deletion.** `<table>_append_only`
    rejects updates to every table except `studies`;
    `studies_forward_once` preserves a study's fixed fields and permits
    only its move from active to terminal with a deciding evaluation of the
    same study. It compares the specification’s JSONB text under collation
    `"C"`. PostgreSQL considers `1` and `1.0` numerically equal, but Lean’s
    natural-number decoder requires the integer representation. The composite
    foreign key keeps the terminal row in that study. These triggers do not cover
    `DELETE` or `TRUNCATE`. Foreign keys constrain references but do not
    make the database an immutable log. Likewise, uniqueness within
    admissions and exclusions does not make them disjoint; that is checked
    by `admittedNotExcluded` and enforced by the runtime's write path.
    See [0012_triggers.sql](../sql/migrations/0012_triggers.sql) and
    [check_admitted_not_excluded.sql](../sql/queries/check_admitted_not_excluded.sql).

20. **Verdict order differs between runtimes.** PostgreSQL sorts submitted
    verdicts by condition name and reloads them under collation `"C"`;
    the in-memory runtime preserves submission order. Collation `"C"`
    compares the bytes of the server encoding. That is the code-point order
    of Lean’s strings, which the writer sorts by and `SqlContract` states,
    only in a database whose encoding is `UTF8`. This also affects
    the order of failing names in `Decision.vetoed`. Only the decision
    label is stored; failing names are rebuilt from the row's verdicts,
    or the terminal evaluation's verdicts for another vetoed row of a
    terminal study. Evaluations load by `(prefix_length, evaluated_at, id)`;
    ties in prefix length are possible under different runtime digests.
    See [Store/Load.lean](../lean/Savi/Store/Load.lean) and
    [Store/Postgres.lean](../lean/Savi/Store/Postgres.lean).

21. **Persistence has representation limits.** Rational columns use exact
    integer numerators and positive integer denominators. Triggers enforce
    integrality and finiteness at insertion. The writer rejects a numerator
    or denominator exceeding 32,768 base-10,000 groups (131,072 decimal
    digits) before binding it. Counts stored in
    `bigint` and `integer` columns have finite ranges despite Lean's
    unbounded `Nat`; the corresponding codec theorems require those
    range bounds. Admission limits in specification JSON are compared as
    `numeric`, without narrowing to `bigint`. Study and evaluation
    identities must be UUIDs in PostgreSQL. The `studyOp` and `studyRead`
    callbacks receive the UUID spelling of the loaded row, including when
    the caller supplied uppercase text. Allocation JSON with both `fixed`
    and `adaptive` keys fails decoding. PostgreSQL `jsonb` rejects NUL in strings. The specification
    JSON round trip is proved through the text
    (`Json.specOfText?_specToText`) for the store’s printer and total
    parser. The parser reads integer numbers only: it refuses a fraction,
    an exponent and a leading zero, and in strings an unpaired surrogate
    escape and an unescaped control character. That the printed text is
    `Lean.Json.compress` of the encoding, and the round trip through
    `jsonb`, are tested. The enrollment data of `protocol_offers.data` is
    stored the same way. `ProtocolStore.dataOfText?_dataToText` is the
    round trip through the printed text, and `ProtocolSqlContract` relates
    a stored offer to the text its insert bound. PostgreSQL returns its own
    rendering of a `jsonb` value, which differs from the bound text in
    whitespace. That this rendering decodes to the same data under
    `dataOfText?` relies on `JsonText.parse` accepting whitespace and is a
    modeling assumption, as for `studies.specification`. The live tests
    exercise it. See
    [Store/Codec.lean](../lean/Savi/Store/Codec.lean),
    [Store/JsonText.lean](../lean/Savi/Store/JsonText.lean),
    [Store/Json.lean](../lean/Savi/Store/Json.lean) and
    [check_evaluations_decided.sql](../sql/queries/check_evaluations_decided.sql).

22. **Connection ownership is part of transaction use.** Attach each idle
    raw connection once, use the managed `Conn`, and keep each `Session`
    inside its callback without reacquiring the same connection. Copies
    of `Conn` share an ownership permit held through commit or rollback.
    Writers explicitly use read committed isolation. After a competing writer
    releases the account or study row lock, subsequent queries see its commits.
    `resume`, `read`, `check` and `checkSql` use read-only repeatable-read
    snapshots. Success requires an active transaction
    before commit, the single `COMMIT` tag, and an idle connection afterward.
    A swallowed SQL error therefore yields a commit-stage error and rollback.
    A transport failure during commit can leave its outcome unknown. A
    rollback failure closes the connection and replaces the primary error only when it was a transaction error.
    See [Store/Basic.lean](../lean/Savi/Store/Basic.lean) and
    [Store/Postgres.lean](../lean/Savi/Store/Postgres.lean).

23. **A protocol move is one transaction on the store and the journal.**
    [0014_protocol.sql](../sql/migrations/0014_protocol.sql) stores the
    journal of `Savi.Protocol` in the `protocol_*` tables beside the rows of
    the runtime. `ProtocolStore.runMoveWith` runs `inspect` on one
    read-only snapshot, planned on the study alone, and every other move in
    one read-committed writing transaction. A writing move first locks the
    single row of `protocol_lock`, so writers of the journal run one at a
    time and the journal a move loads is the one it commits to. It then
    loads the whole journal and, under its row lock, the study the move
    names, runs the plan of `Savi.Protocol.plan` with the operations of the
    runtime on the open session, and writes the journal rows of what the
    plan changed before the commit. A plan the protocol refuses, a
    transition the runtime refuses and a failed query each fail the body,
    and the rollback discards the rows of both. No reconciliation between
    the store and the journal is needed. The tickets of a move come from
    the host’s `draw`, outside the transaction: a rollback does not return
    the tickets the move drew. Each writing move reads every journal row,
    so its cost grows with the journal.
    A failed move returns a `Store.Error`. `refusal?` reads a refusal of
    the protocol or of the runtime from it. Any other failure, such as a
    database error, is no refusal. An identity that is not the stored
    spelling of a study is refused by policy. An unknown study fails the
    load with the runtime’s `unknownStudy`, where the in-memory plan refuses
    by policy.
    Update triggers reject changes to every protocol table except the pause
    flag of `protocol_studies`, whose identity and source cursor
    `protocol_studies_pause_only` fixes. `protocol_commitments_kind` lets a
    registration record its source cursor alone and an allocation its
    ordinal alone. As for the runtime’s tables, these triggers do not cover
    `DELETE` or `TRUNCATE`.
    `PostgresProtocol.checkProtocol` evaluates twelve predicates on loaded
    rows and `checkProtocolSql` one violation query each: dense keys of
    offers, releases, commitments, deliveries and each study’s allocations,
    allocations that name offers in source order and equal the study’s
    enrollments, commitments that are the registration and then the
    allocations of each study, every stored study registered, and
    deliveries of released, enrolled units. They do not establish the
    protocol invariant. `checkProtocol` and writing moves decode
    `protocol_offers.data` and `protocol_deliveries.outcome` through
    `dataOfText?` and the outcome codec, failing closed with `Error.corrupt`
    on malformed out-of-band payloads; `checkProtocolSql` checks relational
    structure without decoding those payloads. Live tests on PostgreSQL 17 and 18 exercise the
    moves of all four designs, the rollback of both row sets, the triggers
    and agreement of the two reports on valid and corrupted journals.
    See [ProtocolStore/Ops.lean](../lean/Savi/ProtocolStore/Ops.lean),
    [ProtocolStore/Postgres.lean](../lean/Savi/ProtocolStore/Postgres.lean),
    [ProtocolStore/Check.lean](../lean/Savi/ProtocolStore/Check.lean) and
    [ProtocolStore/Test/ProtocolLiveRunner.lean](../lean/Savi/ProtocolStore/Test/ProtocolLiveRunner.lean).

24. **Persisted protocol steps assume the contract of the queries.**
    `ProtocolSqlContract` extends `SqlContract` with the protocol’s queries
    on a backend whose states hold the protocol tables and an entropy: a
    raw tape of tickets and the number drawn. It is a modeling assumption
    on the database, like `SqlContract`. Each select returns its table in
    the order of its `ORDER BY`. An insert into a relation read back in an
    order appends its row only when the key of the row lies beyond the keys
    stored, which the writer meets by numbering from the loaded journal
    under the protocol lock. A study insert requires a study with no row
    and so, by the foreign key, no allocation. An allocation commitment
    names the allocation stored at its ordinal. `commitKeeps` requires a
    writing transaction to roll the store and the tables back together or
    to commit one run of its body. It does not state the entropy after a
    rollback. A transport failure during commit can
    leave the outcome unknown to the caller; the contract describes the
    states of the database. Under the contract,
    `ProtocolSqlContract.runMove_sound` makes every run of a move from a
    state with the protocol invariant a rollback that does not return or a
    `ProtocolStep` on the store and the journal the backend holds, so
    `ProtocolStep.sound` applies to committed moves.
    `SqlEnvironment` adds, for a trace, a function `exec` that computes a
    run of each program. That the runs of the backend are those `exec`
    computes is a modeling assumption: it makes the database deterministic
    given its state and tape. The initial database must have the invariant
    and hold no eligible commitment. `execSqlTrace`, its certification and
    the nine `ProtocolStore.certified_*` bounds are stated in
    `Savi.StoreSoundness`, since strategies and traces are defined with
    the probability model. `SQLSTATE` values, the SQL text, the server, its
    triggers and the wire protocol stay outside the proof.
    A [relational emulator](../lean/Test/ProtocolEmulator.lean) of the
    protocol’s queries beside those of the runtime keeps its tables in
    insertion order and sorts every ordered select when it reads. It meets
    `ProtocolSqlContract`, so the contract is satisfiable, and the
    [unit test](../lean/Savi/ProtocolStore/Test/ProtocolStoreTest.lean)
    runs protocol moves through `runMoveWith` on it. The
    [infinite-tape witness](../lean/Test/ProtocolStoreSoundnessTest.lean)
    instantiates the assigned sharp bound and the portfolio bound on the
    emulator under a product of uniform laws. Its database starts with one
    funded assigned study registered and one unit offered. Forward lemmas
    of the emulator compute the reply and the database of each move for
    every ticket of the tape. With probability one half the actor requests
    enrollment, the request commits the raw ticket at the number of tickets
    drawn and `sqlDrawIndex` is `some 3`. The source then releases the
    unit, delivers its outcome in the assigned arm and settles the prefix,
    and the actor submits verdicts. On the candidate arm the reply carries
    a rejection receipt, which
    `runSqlStrategy_receipt_mem_protocolRejections` places in the rejection
    event. On the baseline arm the evaluation continues without a receipt.
    With probability one half intake stops before the request,
    `sqlDrawIndex` is `none` and a latent padding draw completes the
    assignment sequence. Both potential scores equal one, so the sharp null
    holds on every tape. See
    [ProtocolStore/Soundness.lean](../lean/Savi/ProtocolStore/Soundness.lean)
    and [StoreSoundness.lean](../lean/Savi/StoreSoundness.lean).

## Experiments HTTP application

25. **The application is a restricted adapter, with its own tested contract.**
    `//apps/experiments:server` serves immutable, two-arm studies with fixed
    allocation, a constant stake grid, and one finalized scalar outcome per
    unit. The application’s order-independence theorem compares successful batch
    histories from the same invariant, already drained store, with a fixed
    roster and no exclusions. A previously scored unit may be waiting behind
    a gap. Both histories deliver the same set of units with consistent
    per-unit values. Physical score-row order, generated UUIDs and request
    counters may differ. The theorem covers the pure recording, scheduling
    and evaluation transitions used inside the endpoint. The HTTP adapter
    and PostgreSQL transaction and persistence behavior are tested. The
    server relies on the pinned `Std.Http` patch to report failed framing
    to the body reader, including errors after a complete JSON value.
    Only a clean end of the request body permits engine dispatch. A client
    disconnect after a complete request can still leave a committed operation
    without a response. The catalog uses fixed parameterized SQL. The application rejects scores
    outside the bound so distinct submitted values cannot collapse to the
    same clipped score on a retry. It admits only the contiguous completed
    enrollment prefix and evaluates each newly admitted unit. Missing
    outcomes can therefore delay every later admission. This ordering does
    not establish the null, correct outcome attribution, or the host's
    exogeneity assumptions. The client asserts that each outcome is final
    after its prespecified observation window, including non-events.
    The adapter caps reduced input denominators at 10^18 and absolute
    reduced numerators at 64 digits. Exact wealth can still reach the
    PostgreSQL `NUMERIC` digit limit in longer studies. Each server uses
    one database connection. Its health endpoint probes only the listener.
    The plaintext listener defaults to `127.0.0.1`. The `--host` option
    accepts any IPv4 address. Keep the listener on loopback and route
    external access through a TLS-terminating reverse proxy with idle timeouts.
    The result reports SAVI evidence and decisions, not Statsig's p-values,
    confidence intervals, or likelihood ratios. A terminal decision is
    retained while outstanding outcomes may continue to update evidence;
    `exhausted` is not acceptance of the null. See the
    [application contract](../apps/experiments/README.md).
