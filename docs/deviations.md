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
- `componentWealthWith`: the specification has no such declaration. Its
  `componentWealth s λ pre` bets one constant stake over the whole prefix,
  while its prose admits any policy whose stake at step `n` is a function of
  the accepted prefix of length `n - 1`. Under the stake-policies decision
  (below), the library defines `componentWealthWith bound margin rule pre` as
  the product over the steps of `pre` of the e-factor of the unit admitted at
  that step at the stake `rule` gives the accepted prefix before it, taking
  `bound margin` explicitly for the reason given under `efactor`. The
  specification's `componentWealth` is the case of a constant rule
  (`componentWealthWith_const`).
- `evidenceWith`: the specification has no such declaration; the mean over
  the components of their `componentWealthWith` under one rule per
  component, taking `bound margin` explicitly for the reason given under
  `efactor`. The specification's `evidence` is the case of the constant rules
  of a grid (`evidenceWith_const`).
- `componentWealthWith_nil`, `componentWealthWith_append`,
  `componentWealthWith_const`, `evidenceWith_nil`, `evidenceWith_const`,
  `evidenceWith_append`: statements of the library, not of the
  specification. `componentWealthWith_append` and `evidenceWith_append` are
  the specification's `componentWealth_append` and `evidence_append` with
  the stake of the admitted unit being each rule applied to `pre`, the
  accepted prefix before it.
- `componentWealthWith_nonneg`, `evidenceWith_nonneg`: statements of the
  library, not of the specification. In place of the specification's
  `0 ≤ λ ≤ 1` on a constant stake they take the hypothesis that the stakes
  the rule gives on every prefix of `pre` lie in `[0, 1]`, together with the
  hypotheses of `efactor_nonneg` on `0 ≤ margin < bound` and on the direct
  and assigned inputs of `pre`.

## Phase 2: specification

- `AccountId`: the specification uses `AccountId` without defining it. The
  library defines it as a structure over the account's text identity.
- `StudyId`: the specification uses `StudyId` without defining it. The
  library defines it as a structure over the study's text identity, the
  canonical text the runtime mints at registration.
- `UnitId`: the specification uses `UnitId` without defining it. The library
  defines it as a structure over the host's text identity of the unit.
- `EnrollmentData`: the specification applies `EnrollmentData` in
  `Valuation.excludeAtEnrollment` and `enroll` without defining it. The
  library defines it as the host's attributes of the unit, a list of name
  and value pairs of strings. An exclusion rule of enrollment scope reads
  nothing else, so this representation bounds what such a rule can decide
  on.
- `StakePolicy.components`: the specification describes the components of a
  constant grid in a comment on `constantGrid` and defines no function
  producing them. The library's `components` maps each exponent `e` of a
  constant grid to `1 / 2 ^ e` and is `[]` for a predictable policy, whose
  stake at each step is a function of the accepted prefix before it and not
  a constant. The empty list is not the policy's stakes: `evidence` over
  `[]` is `0`, so the stakes of a predictable policy are never read from
  `components`. The specification gives a predictable policy no evaluation
  path: its `evidence s λs pre` takes one constant stake per component over
  the whole prefix, and its `Runtime` class has no argument through which
  the host supplies a per-step rule. The library's path is `evidenceWith`
  (Phase 1) over the components of the host's `StakeRule` (below); binding
  the rule to the study at registration is an obligation on the Runtime
  layer.
- `StakePolicy.rules`: the specification defines no such function. The
  library's `rules` maps each component of a constant grid to the constant
  function of the accepted prefix returning it, so that a constant grid
  evaluates through `evidenceWith` (`StudySpec.evidenceWith_const`), and is
  `[]` for a predictable policy, as `components` is, its rules being the
  host's `StakeRule`.
- `StakeRule`: the specification has no such declaration; its
  `StakePolicy.predictable name digest` names a host policy and its
  `Runtime` class carries no argument through which the host supplies the
  policy's rules. Under the stake-policies decision (below), the library
  defines `StakeRule` as what the host supplies in-process at registration:
  the rule's digest and one function per component from the accepted prefix
  before a step to the stake of that step. A `predictable` policy is bound
  to the `StakeRule` with its digest as the valuation is bound by its
  digest; enforcing that binding at registration is an obligation on the
  Runtime layer, and the service surface refuses `predictable` policies at
  `Register` because a wire encoding cannot carry a function.
- `StudySpec.efactor`: the specification's signature `efactor (s : StudySpec)
  (λ : ℚ)` is provided under the `StudySpec` namespace, reading `s.bound` and
  `s.margin` and applying Core's `efactor`, because Core owns the bare name
  with the parameters explicit (Phase 1). Its assigned case is Core's and
  inherits Core's deviation: it bets against `bound / min p (1 - p)`, the
  range of the inverse-propensity-weighted score, not against `bound` as the
  specification writes.
- `StudySpec.componentWealth`: the specification's `componentWealth s λ pre`
  under the `StudySpec` namespace, applying Core's `componentWealth` to
  `s.bound` and `s.margin`, for the reason given under `StudySpec.efactor`.
- `StudySpec.evidence`: the specification's `evidence s λs pre` under the
  `StudySpec` namespace, applying Core's `evidence` to `s.bound` and
  `s.margin`, for the reason given under `StudySpec.efactor`.
- `StudySpec.componentWealthWith`: the specification has no such
  declaration; Core's `componentWealthWith` (Phase 1) under the `StudySpec`
  namespace, applied to `s.bound` and `s.margin`.
- `StudySpec.evidenceWith`: the specification has no such declaration;
  Core's `evidenceWith` (Phase 1) under the `StudySpec` namespace, applied
  to `s.bound` and `s.margin`. A constant grid is evaluated by it through
  `StakePolicy.rules` and a predictable policy through the components of the
  host's `StakeRule`.
- `StudySpec.decide`: the specification's `decide s n e v` under the
  `StudySpec` namespace, applying Core's `decide` to `s.minAdmitted`,
  `s.maxAdmitted` and `s.alpha`, for the reason given under
  `StudySpec.efactor`. The order of its tests is Core's, recorded under
  `decide` in Phase 1.
- `StudySpec.componentWealth_append`: the specification's statement over a
  `StudySpec`, under the `StudySpec` namespace for the reason given under
  `StudySpec.efactor`; it is Core's `componentWealth_append` applied to
  `s.bound` and `s.margin`.
- `StudySpec.evidence_append`: the specification's statement over a
  `StudySpec`, under the `StudySpec` namespace; Core's `evidence_append`
  applied to `s.bound` and `s.margin`.
- `StudySpec.componentWealthWith_append`, `StudySpec.evidenceWith_append`:
  statements of the library, not of the specification; Core's
  `componentWealthWith_append` and `evidenceWith_append` (Phase 1) applied to
  `s.bound` and `s.margin`.
- `StudySpec.evidenceWith_const`: a statement of the library, not of the
  specification: the evidence under `s.stakes.rules` is the evidence over
  `s.stakes.components`, which for a constant grid says that the evaluation
  under stake rules agrees with the specification's `evidence` on the grid,
  and for a predictable policy equates two evaluations over `[]`. It is
  Core's `evidenceWith_const` (Phase 1) applied to `s.bound`, `s.margin` and
  `s.stakes.components`.
- `StudySpec.rejectNull_implies_verdicts`: the specification's statement
  over a `StudySpec`, under the `StudySpec` namespace; Core's
  `rejectNull_implies_verdicts` applied to `s.minAdmitted`, `s.maxAdmitted`
  and `s.alpha`.
- `StudySpec.rejectNull_implies_window`: the specification's statement over
  a `StudySpec`, under the `StudySpec` namespace; Core's
  `rejectNull_implies_window` applied to `s.minAdmitted`, `s.maxAdmitted`
  and `s.alpha`. The conclusion `s.minAdmitted ≤ n ∧ 1 / s.alpha ≤ e` is the
  specification's.
- `StudySpec.decide_exhausted_iff`: the specification's statement over a
  `StudySpec`, under the `StudySpec` namespace; Core's
  `decide_exhausted_iff` applied to `s.minAdmitted`, `s.maxAdmitted` and
  `s.alpha`.
- `StudySpec.Valid`: keeps the specification's six conjuncts as written and
  gains four, `fixed`, `selection`, `stakes` and `assignedSelection`, each
  recorded below under its name.
- `StudySpec.Valid.fixed`: a fixed allocation lies strictly between `0` and
  `1`. The library records every propensity as `k / 2^53` with `k` kept
  inside `[1, 2^53 - 1]` (`propensity_grid`, `propensity_pos_lt_one`) and
  assigns both arms by the recorded value, so a registered `fixed 0` or
  `fixed 1`, which names a single arm, would be honoured as an allocation
  that draws both arms; validity refuses it. Every other registration is
  honoured as the recorded value described under `propensity`, which differs
  from the registered value whenever that is not `k / 2^53` for a `k` in
  `[1, 2^53 - 1]`. The conjunct is not what keeps the inverse-propensity
  weights finite: those weights take the recorded propensity, not the
  registered value, and are finite for every registration.
- `StudySpec.Valid.selection`: a selection ratio lies in `(0, 1]`, which the
  specification states only in a comment on `Selection.ratio`.
- `StudySpec.Valid.stakes`: a constant grid has at least one exponent,
  because the evidence divides by the number of components and the
  specification's `evidence` is `0`, not `1`, over an empty grid.
- `StudySpec.Valid.assignedSelection`: the `assigned` design selects every
  enrolled unit, because one ticket decides both selection and arm, and the
  two threshold events on the same ticket are not independent, which would
  break the assignment exogeneity `ipw_efactorNull` relies on among selected
  units.
- `StudySpec.validate`: the specification has `Register` check
  `StudySpec.Valid` (section 7) and names no check function; the roadmap
  (`roadmap.md`, phase 2) lists a decidable check that agrees with the
  proposition, and the library names it `StudySpec.validate`. It is
  `Except String Unit`, succeeding exactly when the specification is valid
  (`validate_ok_iff_valid`) and otherwise naming the first failing
  requirement in the order of the conjuncts of `StudySpec.Valid`; the
  instance `StudySpec.decidableValid` decides `s.Valid` by running it.
- `ExclusionScope.baselineOutcome`: the specification's comment reads "the
  baseline arm's outcome only (paired design)"; the library's reads that
  outcome as its stored clipped score, for the reason given under
  `Valuation.excludeByBaseline`.
- `Valuation.excludeByBaseline`: reads the stored score of the baseline
  arm's outcome (`ℚ`), not the outcome, because outcomes never cross the
  runtime boundary and the runtime applies the rule at admission from stored
  data. A rule of this scope therefore reads nothing the clipped score does
  not carry: whatever of the outcome the host's valuation and the clipping
  discard is invisible to it. The candidate outcome is still not an
  argument, so the declared scope is enforced by the type as the
  specification requires.
- `selection_deterministic`: the specification's ratio branch is the
  proposition `(t : ℚ) < p * 2 ^ 53`; `selected` is `Bool`-valued, so the
  branch is `Decidable.decide ((t.value : ℚ) < p * 2 ^ 53)`, and the ticket
  enters through its value. The statement is the definition of `selected`
  and the proof is by reflexivity. The invariant the specification's table
  attaches to the name, that the stored selection is decided by the
  enrollment ticket, is a statement about `enroll`: establishing the
  equation between the stored `Enrollment.selected` and `selected s ticket`
  is an obligation on the Runtime layer.
- `armOf`: the specification applies `armOf p t` in `AssignmentExogenous`
  and `arms_from_tickets` without defining it. The library defines it as
  `candidate` exactly when the ticket is below `p · 2^53`, the convention
  the specification states for `Selection.ratio`.
- `armOf_ticket_bound`: the specification applies `armOf` in
  `AssignmentExogenous` and `arms_from_tickets` but states no theorem about
  it; the name is a phase-2 deliverable of the roadmap (`roadmap.md`),
  listed there without a statement. The library states it for the
  propensities `k / 2^53`: for a natural `k`,
  `armOf (k / 2 ^ 53) t = candidate ↔ t.value < k`. The companions
  `armOf_candidate_iff`, `armOf_baseline_iff`, `armOf_of_nonpos`,
  `armOf_of_one_le` and the exact count `armOf_candidate_count` (the
  propensity `k / 2^53` with `k ≤ 2^53` assigns the candidate arm to exactly
  `k` of the `2^53` tickets, listed by `Ticket.below Ticket.space`) are
  stated alongside.
- `propensity`: the specification applies `propensity s state` without
  defining it or its state. The library takes as state the evidence of the
  accepted prefix at enrollment and returns `k / 2^53` with `k` kept inside
  `[1, 2^53 - 1]`, so that each arm is assigned to at least one ticket
  (`propensity_grid`, `propensity_pos_lt_one`); exactly `k` of the `2^53`
  tickets are assigned the candidate arm (`armOf_candidate_count`). Without
  an allocation `k` is `2^52`, the propensity `1 / 2`. A fixed allocation
  `c` takes `k = ⌈c · 2^53⌉` before it is kept inside `[1, 2^53 - 1]`: for
  `c` in `(0, (2^53 - 1) / 2^53]` the propensity is the least `k / 2^53` at
  or above `c`, and outside that interval it is `1 / 2^53` for `c ≤ 0` and
  `(2^53 - 1) / 2^53`, which lies below `c`, for `c` above
  `(2^53 - 1) / 2^53`. An adaptive allocation with floor `f` takes the `k`
  nearest to `e / (1 + e) · 2^53`, ties rounding up, kept inside
  `[⌈f · 2^53⌉, ⌊(1 - f) · 2^53⌋]` and then inside `[1, 2^53 - 1]`:
  evidence `1` gives `1 / 2`, and growing evidence moves the propensity
  toward the candidate arm. The specification fixes no adaptive rule; this
  one is the library's.
- `allocation_within_floor`: takes `s.Valid` in addition to
  `s.allocation = some (.adaptive f)`, because the specification's statement
  is false exactly when `f > 1 / 2`: the interval `[f, 1 - f]` is then empty.
  For every `f ≤ 1 / 2` the statement holds, for a negative `f` because the
  propensity lies in `(0, 1)`; `allocation_within_floor_of_le_half` states
  it under that hypothesis alone, and `allocation_within_floor` follows from
  it through `Valid.floor`, the only conjunct it uses. The state is the
  evidence at enrollment, as under `propensity`.

## Review decisions after phases 1 and 2

Three decisions taken on review of the first two checkpoints; each names the
declarations it governs.

- Axiom check (`lean/Test/AxiomCheck.lean`, `core_axioms_test`,
  `spec_axioms_test` and one such test per later layer): every public
  theorem of a layer is enumerated by name in a `lean_test` that fails unless
  each enumerated theorem exists, is a theorem and depends on no axiom outside
  `propext`, `Classical.choice` and `Quot.sound`, and fails when a public
  theorem of the layer is absent from the enumeration. The brief's "exactly
  these three axioms" is read as "no axiom outside exactly these three": a
  theorem proved by reflexivity or by a structure field depends on none of
  them, and a theorem proved by decidable computation depends on `propext`
  alone, so equality with the three-element set is not a property every
  theorem can have. The check prints each theorem's actual axiom set. The
  `lean_assurance_test` targets of `rules_lean` stay alongside: they audit
  the whole imported environment for `sorry`, unsafe, partial, opaque,
  `implemented_by`, extern and native reachability, which the enumeration
  does not.
- `efactor` (assigned design): the correction recorded under Phase 1 is
  accepted. Betting against the range of the inverse-propensity-weighted
  score, `bound / min p (1 - p)`, rather than against `bound` is the
  construction the library keeps; `betFactor_ipwScore_counterexample`
  stays as the named counterexample to the specification's form, and the
  Phase 1 entry is the record.
- Stake policies: evaluation is generalized so that each component's wealth
  is the product over the steps of the accepted prefix of the bet factor at
  that step's stake, the stake being a function of the accepted prefix
  before the step (`componentWealthWith`, `evidenceWith`); the constant grid
  is the special case whose stake function is constant, and
  `evidenceWith_const` states that the generalized evaluation on a constant
  grid equals `evidence`. In the Lean library a predictable policy is
  supplied in-process at registration as a stake rule (`StakeRule`: the
  rule's digest and its component functions) and is bound to the study like
  the valuation: registration refuses a `predictable` policy whose digest
  is not the supplied rule's, and evaluation applies the rule. The service
  surface refuses `predictable` policies at `Register` with the stated
  reason that a wire encoding cannot carry a function. `betFactor_efactorNull`
  quantifies over predictable stakes, so the theory covers both paths.
