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
  canonical text the runtime draws from its tickets at registration.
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

## Phase 3: theory

Throughout Theory the specification's binder `λ` is written `stake`, as in
Core, and its `prefix` is written `prefixInputs`, because `prefix` is a
reserved token in Lean 4. Processes are real-valued: the core functions on
exact rationals enter the statements through the cast to the reals. The
named theorems live in `namespace Savi`; the helper lemmas of the layer live
in `Savi.Theory`, are statements of the library and not of the
specification, and are recorded here only where they carry a definition the
named theorems depend on. Every hypothesis on a conditional expectation or on
a distribution is a modeling assumption that stored data cannot check; the
docstrings name them as such.

- `EFactorNull`: the specification defines it as the proposition that the
  conditional expectation of `E (n + 1)` given `F n` is at most one, for a
  rational-valued `E`. The library defines it as a structure over a
  real-valued `E : ℕ → Ω → ℝ` with four fields: `nonneg`, `bounded` (each
  e-factor is bounded above), `stronglyMeasurable` (the e-factor of unit
  `n + 1` is measurable at time `n + 1`) and `null` (the specification's
  inequality). Mathlib's conditional expectation is `0` on a non-integrable
  function, so the specification's bare inequality is vacuous for
  non-integrable e-factors and carries no supermartingale; nonnegativity and
  measurability at admission are what `product_supermartingale` needs, and
  boundedness is what makes the wealth integrable, since a product of
  integrable factors is not integrable in general. For bet factors all four
  hold by construction (`betFactor_efactorNull`, `ipw_efactorNull`); for the
  `direct` design they are modeling assumptions on the host's e-factors, and
  `bounded` excludes a host e-factor that is integrable but unbounded, which
  the runtime accepts as any nonnegative rational. The fields carry content
  on a finite measure, where a bounded measurable e-factor is integrable; on
  an infinite measure the `null` field can hold trivially for the reason just
  given, and every theorem drawn from the null assumes a finite or
  probability measure. Real-valued because the e-factor sequences of the
  library are the casts of Core's rational functions.
  `EFactorNull.integrable`, that every e-factor is integrable on a finite
  measure, is stated in the `Savi` namespace so that it projects from the
  structure.
- `ScoreNull`: the specification defines it as the proposition that the
  conditional mean of the cast clipped score of unit `n + 1` given `F n` is
  at most the margin. The library defines it as a structure with that
  inequality as its `null` field and a `measurable` field, the score of unit
  `n + 1` measurable at time `n + 1` (rationals carry the discrete
  σ-algebra), without which the inequality is vacuous for the reason given
  under `EFactorNull` and the bet factor is not adapted. As under
  `EFactorNull`, the inequality carries content on a finite measure.
- `CounterfactualNull`: the specification applies `CounterfactualNull μ F s D`
  in `ipw_efactorNull` without defining it, over one score process. The
  library defines it over both arms' scores `Yc Yb : ℕ → Ω → ℚ` of every
  unit: each measurable at the unit's admission, and the conditional mean
  given the past of the candidate arm's clipped score minus the baseline
  arm's clipped score at most the margin. This is the reading recorded under
  `efactor` in Phase 1; only the observed arm's score is ever stored, the
  other arm's is the modeling assumption's, and the observed score is
  `observedScore A Yc Yb`. A single score process cannot express the null on
  the counterfactual difference.
- `AssignmentExogenous`: the specification defines it on the filtration
  alone, as `A (n + 1) = armOf (P n) (T n)` with `P n` and a ticket `T n`
  both `F n`-measurable. A ticket measurable at time `n` makes the arm of
  unit `n + 1` predictable, and inverse-propensity weighting is then biased,
  so that form does not yield `ipw_efactorNull`. The library defines it on
  the measure, as a structure: the propensity `P n` is `F n`-measurable, the
  arm `A (n + 1)` is `F (n + 1)`-measurable, and given `pastAndScores F Yc Yb
  n`, the past together with both arms' scores of unit `n + 1`, the
  candidate arm is assigned with conditional probability `P n`
  (`candidateIndicator`). It is the hypothesis the proof uses, and it is
  delivered by a ticket drawn fresh at enrollment, independent of the past
  and of the unit's outcomes, through `armOf` (`armOf_candidate_count`); the
  layer states it as a modeling assumption, and
  `AssignmentExogenous_of_uniformTickets` (below) derives it from the
  distribution of tickets `UniformTickets` together with the stored-data
  invariant `arms_from_tickets`, the equation `A = armOf P T` over stored
  tickets established by the Runtime layer. The library's form changes what
  the filtration the null is conditioned on contains: the ticket and the
  arm of unit `n + 1` enter it at time `n + 1`, where the specification's
  `Measurable[F n] (T n)` puts the ticket at time `n`. The two forms are not
  merely different but incompatible under a positive floor on the
  propensity, which `ipw_efactorNull` needs: on a probability measure with
  both arms' scores measurable at admission, the `exogenous` field with
  `F n`-measurability of `A (n + 1)` forces the conditional probability of
  the candidate arm to be the arm's own indicator, which takes no value in
  `[f, 1 - f]` (`Theory.assignmentExogenous_not_predictable`, concluding
  `False`), and an `F n`-measurable ticket with `A (n + 1) = armOf (P n)
  (T n)` gives such an arm
  (`Theory.assignmentExogenous_not_of_ticket_predictable`). So
  `ipw_efactorNull` and `anytime_typeI_le_assigned` say nothing on a model
  in which the ticket of unit `n + 1` belongs to `F n`; their filtration is
  one in which the past `F n` carries nothing of that ticket, which an
  admission order chosen from the tickets or arms of units not yet admitted
  would violate. The two helper definitions
  `pastAndScores`
  (the σ-algebra `F n ⊔ comap (Yc (n + 1)) ⊤ ⊔ comap (Yb (n + 1)) ⊤`) and
  `candidateIndicator` (the indicator of the candidate arm, as a real) are
  the library's.
- `efactorSeq`: the specification applies `efactorSeq s Λ D` in
  `anytime_typeI_le` without defining it. The library defines it as the cast
  `fun n ω => ((betFactor s.bound s.margin (Λ (n - 1) ω) (D n ω) : ℚ) : ℝ)`,
  the process the specification writes out in `betFactor_efactorNull`. Index
  `0` is unused. It is the e-factor sequence of the scored inputs, and also
  of the paired inputs, of `D` (`efactorSeq_eq_efactorSeqOf`,
  `efactorSeq_eq_efactorSeqOf_paired`, both by definition).
- `scoredInputs`, `pairedInputs`, `directInputs`, `assignedInputs`,
  `efactorSeqOf`: the specification has no such declarations. They are the
  input processes of the four designs, each the per-unit `Input` the runtime
  builds for an admitted unit (`inputOf` of the Runtime layer: `.direct e`,
  `.scored d`, `.paired (c - b)`, `.assigned a p d`), as processes:
  `scoredInputs D n` is `.scored (D n)`, `pairedInputs D n` is
  `.paired (D n)`, `directInputs E n` is `.direct (E n)`, and
  `assignedInputs A P D n` is `.assigned (A n) (P (n - 1)) (D n)`, the arm
  of unit `n`, the propensity recorded at its enrollment and its observed
  score. `efactorSeqOf s Λ X n` is the cast of `s.efactor (Λ (n - 1)) (X n)`,
  the e-factor sequence of an arbitrary input process `X` at the predictable
  stakes `Λ`; the specification's `efactorSeq` is its instance at the scored
  inputs, the e-factor sequence of the assigned design its instance at the
  assigned inputs, and at the direct inputs it is the host's e-factor process
  itself at every stake (`efactorSeqOf_directInputs`). The anytime guarantee
  is stated over `efactorSeqOf` so that every design's accepted prefix, as
  the runtime stores it, is covered.
- `observedScore`, `assignedEfactorSeq`: the specification has no such
  declarations. `observedScore A Yc Yb n` is the assigned arm's score of unit
  `n`, and `assignedEfactorSeq s Λ A P D` is the cast of Core's `efactor` of
  the assigned input `(A n, P (n - 1), D n)` at the stake `Λ (n - 1)`: the
  e-factor sequence of the assigned design, whose bet is Core's, against
  `bound / min p (1 - p)` (Phase 1). It is `efactorSeqOf s Λ (assignedInputs
  A P D)` by definition (`assignedEfactorSeq_eq_efactorSeqOf`).
- `wealth`, `mixture`, `evidenceProcess`, `evidenceProcessOf`,
  `StudySpec.threshold`: the specification has no such declarations; it
  writes the wealth out as `∏ i ∈ range n, E (i + 1)` and the mixture as
  `(λs.map ...).sum / λs.length`. The library names them: `wealth E n` is
  that product, `mixture components W n` that mean over a list of components
  of any type, stakes or stake rules, `evidenceProcessOf s X` is the mean over
  the constant grid `s.stakes.components` of the wealth of `efactorSeqOf s
  (fun _ _ => stake) X`, `evidenceProcess s D` is its instance at the scored
  inputs (`evidenceProcess_eq_evidenceProcessOf`), and `s.threshold` is
  `1 / (s.alpha : ℝ)`. The evidence process at `n` is the cast of the
  specification's `evidence` over the accepted prefix of length `n`
  (`evidenceProcessOf_eq_cast`, `evidenceProcess_eq_cast`).
- `prefixOf`, `prefixInputs`: the specification applies `prefix D n ω` in
  `anytime_typeI_le` and `notCrossed_by_max_le` without defining it. The
  library defines `prefixOf X n ω` as the accepted prefix of length `n` of an
  input process `X`, the inputs of the first `n` admitted units in admission
  order, and `prefixInputs D` as `prefixOf (scoredInputs D)`, the accepted
  prefix of a score design; the paired design's accepted prefix is
  `prefixOf (pairedInputs D)`, over which the evidence is the same
  (`evidence_paired_eq_scored`), and the assigned and direct designs' are
  `prefixOf` of their input processes. The name avoids the reserved token,
  as noted above.
- `crossingIndex`: the specification applies `crossingIndex s D` without
  defining it. The library defines it as the first prefix length at most
  `maxAdmitted` at which the evidence process reaches the threshold, and
  `maxAdmitted` when there is none (`hittingBtwn (evidenceProcess s D)
  (Set.Ici s.threshold) 0 s.maxAdmitted`). The truncation is the study's:
  it is exhausted at `maxAdmitted`, and an untruncated first crossing need
  not be integrable.
- `growthRate`: the specification has no such declaration. `growthRate s δ
  stake := stake * (δ - margin) / (bound + margin) - stake ^ 2` is the lower
  bound on the conditional mean of one log-wealth increment of the component
  with stake `stake` under conditional drift `δ` (`Theory.growthRate_le_condExp_log`,
  from `x - x ^ 2 ≤ log (1 + x)` for `x ≥ -1/2`, `Theory.log_one_add_ge_sub_sq`);
  `waldBound` and `azumaExponent` are stated through it.
- `waldBound`: the specification applies `waldBound s δ` without defining
  it. The library's `waldBound s δ stake := (log (K / alpha) + log (1 +
  stake)) / growthRate s δ stake`, `K` the number of components, names the
  component the bound goes through: the specification's form names no
  component and no constant, and the Wald-type expression needs the
  log-growth rate of a specific bet. The component's wealth must reach
  `K / alpha` for the mean over the `K` components to reach `1 / alpha`, and
  the overshoot of one step is at most one e-factor, at most `1 + stake`.
- `azumaExponent`: the specification applies `azumaExponent s δ` without
  defining it. The library's `azumaExponent s δ stake := growthRate s δ
  stake ^ 2 / (2 * log ((1 + stake) / (1 - stake)) ^ 2)` names the
  component, for the reason given under `waldBound`; the denominator is
  twice the squared width of the range `[log (1 - stake), log (1 + stake)]`
  of one log-wealth increment.
- `rejectionSet`, `falseRejectionCount`: the specification applies
  `falseRejectionCount studies` without defining it. The library defines
  `rejectionSet s X V` as the outcomes on which `s.decide` on the constant
  grid's evidence over the accepted prefix of the input process `X`, with
  the verdicts `V`, is `rejectNull` at some prefix length, and
  `falseRejectionCount studies NullHolds X V ω` as the sum over
  `i : Fin studies.length` of the indicator of `NullHolds i ∧ ω ∈
  rejectionSet (studies.get i) (X i) (V i)`: each study has its own input
  process `X i`, of whichever design, and verdict process `V i`, and
  `NullHolds : Fin studies.length → Prop` is the named modeling assumption of
  which nulls hold. The decision is on the constant grid's evidence, so a
  study registered with a predictable policy, whose grid has no components
  and whose evidence over it is `0`, has an empty rejection set and
  contributes `0` to the count whatever its inputs, verdicts and null,
  although the runtime charges its `alpha` to the account. The count over
  every charged study is `falseRejectionCountWith`, below.
- `rejectionSetWith`, `falseRejectionCountWith`: statements of the library,
  not of the specification. `rejectionSetWith s rules X V` is the outcomes
  on which `s.decide` on `s.evidenceWith rules (prefixOf X n ω)`, the
  evidence under the stake rules `rules` over the accepted prefix, with the
  verdicts `V`, is `rejectNull` at some length, and `falseRejectionCountWith
  studies NullHolds rules X V` is the count over `i : Fin studies.length`
  with each study's own rules `rules i`: the host's stake rules for a
  predictable policy and the constant rules of its grid for a constant grid
  (`StakePolicy.rules`), so that every study charged to the account is
  counted. The constant-grid count is the instance at the constant rules of
  every grid (`Theory.rejectionSet_eq_rejectionSetWith`,
  `Theory.falseRejectionCount_eq_falseRejectionCountWith`).
- `Arm.instFintype`, `Arm.instMeasurableSpace`: the specification has no
  such declarations. Arms are finite and carry the discrete σ-algebra, so
  that the arm process is measurable exactly when its level sets are.
- `Input.instMeasurableSpace`, `Input.instCountable`: the specification has
  no such declarations. Inputs carry the discrete σ-algebra and are countable
  (an input is determined by its constructor, its rationals and its arm), so
  that an input process is measurable exactly when its level sets are and a
  countable union over inputs is measurable, which
  `Theory.measurable_comp_prefixOf` needs. `Countable` is a proposition, so
  the toolchain registers the instance as a theorem and the axiom checks
  enumerate it.
- `betFactor_efactorNull`: `hdesign : s.design ≠ .direct` is added, because
  validity gives `0 ≤ margin < bound` only for non-`direct` designs and the
  bet factor is not an e-factor without it; `[IsFiniteMeasure μ]` is added
  for the conditional expectation of constants; `ScoreNull` and
  `EFactorNull` are the structures above; the conclusion is
  `EFactorNull μ F (efactorSeq s Λ D)`, definitionally the specification's
  process cast to the reals. The stake process `Λ` is predictable and in
  `[0, 1]` as the specification states, so a predictable stake rule's
  components are covered as well as the constant grid.
- `product_supermartingale`: the specification's `hE : Adapted F (fun n ω =>
  (E n ω : ℝ))` and `hnn : ∀ n ω, 0 ≤ E n ω` are fields of `EFactorNull`,
  together with the `bounded` field that makes the wealth integrable;
  `E : ℕ → Ω → ℝ` is real-valued; `[IsFiniteMeasure μ]` is added. The
  conclusion is the specification's product, definitionally
  `Supermartingale (wealth E) F μ`.
- `mixture_supermartingale`: the specification's `hne : λs ≠ []` is dropped:
  for the empty list the process is `0 / 0 = 0` in the reals, the zero
  process, a supermartingale, so the statement holds without it and is
  stronger. No finiteness of the measure is assumed: the zero martingale and
  the sum and nonnegative scaling of supermartingales need none. It is the
  instance at a list of stakes of `Theory.mean_supermartingale`, the same
  statement over a list of components of any type, which the stake-rule form
  of the anytime guarantee applies to a list of rules.
- `ville`: `[IsProbabilityMeasure μ]` is added. The specification's bound
  `1 / a` is `μ Ω / a` in general and equals `1 / a` exactly for a
  probability measure; the specification's guarantees are probabilities.
  Otherwise the statement is the specification's. Within a finite horizon
  the bound is `Theory.measure_crossing_within_le`: optional stopping at
  the first crossing and Markov's inequality; the full event is the
  monotone union over horizons.
- `Theory.mixture_crossing_le`: a statement of the library, not of the
  specification: Ville's inequality for the mean over a nonempty list of
  components, stakes or stake rules, of component processes each starting at
  one and nonnegative, when the mean is a supermartingale. Through
  `Theory.measure_mean_crossing_le`, which adds the case of the empty list
  and the threshold `1 / alpha` of a valid specification, it is what
  `anytime_typeI_le` applies to the evidence process and
  `anytime_typeI_le_rules` to the evidence under stake rules; the
  supermartingale property of the mean comes from
  `Theory.mean_supermartingale`.
- `anytime_typeI_le`: the specification's rejection set is over `evidence s
  (Λ n ω) (prefix D n ω)`, a stake list per time and a score process, under
  the single null `EFactorNull μ F (efactorSeq s Λ D)`; in the specification
  that form covers every design because its `efactor` of an assigned input
  is a bet factor on the weighted score, which the corrected `efactor` of
  Phase 1 is not (`betFactor_ipwScore_counterexample`), so no score process
  makes the specification's form cover the assigned design's accepted
  prefix. The library therefore states the theorem over an arbitrary input
  process `X : ℕ → Ω → Input`: the set is over the constant grid's evidence
  `s.evidence s.stakes.components (prefixOf X n ω)`, the evidence the runtime
  evaluates over the accepted prefix it stores, whatever the design, under
  the e-factor null of the e-factor sequence `efactorSeqOf s (fun _ _ =>
  stake) X` of every component `stake` of the grid: each component is its
  own e-process, and a single stake process does not describe the grid
  mixture. The designs instantiate it: `anytime_typeI_le_score` (scored
  inputs, under `ScoreNull`), `anytime_typeI_le_paired` (paired inputs,
  under `ScoreNull` of the paired score), `anytime_typeI_le_assigned`
  (assigned inputs of the observed scores, under the hypotheses of
  `ipw_efactorNull`) and `anytime_typeI_le_direct` (direct inputs, under
  `EFactorNull` of the host's e-factor process, the modeling assumption of
  that design). The verdicts `verdicts : ℕ → Ω → List Verdict` are an
  arbitrary process, since conditions only prevent rejection;
  `[IsProbabilityMeasure μ]` is added for Ville's bound. The set is over the
  specification's `decide`, so it counts rejection at every prefix length at
  or above `minAdmitted`, including lengths beyond `maxAdmitted` (Phase 1,
  `decide`); the runtime's stored rejections are a subset. For a predictable
  policy the grid has no components, the evidence over it is `0` and the set
  is empty, so this statement is vacuous for it; that policy's guarantee is
  `anytime_typeI_le_rules`, over the evidence under stake rules. The
  specification's table names `ValuationFixed` as a hypothesis of this
  theorem; the theorem is stated on the input process as given, and
  fixedness of the valuation is the run-checkable `valuationFixed` of the
  Runtime layer.
- `anytime_typeI_le_score`, `anytime_typeI_le_paired`: statements of the
  library, not of the specification: `anytime_typeI_le` at the scored and at
  the paired inputs of a score process under `ScoreNull`, through
  `betFactor_efactorNull` at every constant stake of the grid, which lies in
  `(0, 1]` by `StakePolicy.mem_components`; a paired input has the e-factor
  of the scored input carrying the same score, so one proof serves both, and
  the set of the paired form is over the `.paired` inputs the runtime stores
  for that design. The score process `D` of the paired form is the stored
  paired score, the candidate outcome's stored clipped score minus the
  baseline outcome's (`inputOf` of the Runtime layer, Phase 4), and not the
  specification's `pairedScore` of the raw values; the `ScoreNull` the host
  accepts for that design is on that process.
- `anytime_typeI_le_assigned`: a statement of the library, not of the
  specification, and the assigned design's anytime guarantee, which the
  specification's `anytime_typeI_le` at `D := ipwScore ...` was to provide:
  under the hypotheses of `ipw_efactorNull`, the decision on the constant
  grid's evidence over `prefixOf (assignedInputs A P (observedScore A Yc
  Yb))`, the `.assigned` inputs the runtime stores, is `rejectNull` at some
  length with probability at most `alpha`. It is `anytime_typeI_le` at the
  assigned inputs, whose per-component e-factor null is `ipw_efactorNull` at
  the constant stake (`assignedEfactorSeq_eq_efactorSeqOf`).
- `anytime_typeI_le_direct`: a statement of the library, not of the
  specification: `anytime_typeI_le` at the direct inputs of the host's
  e-factor process `E`, under `EFactorNull μ F (fun n ω => (E n ω : ℝ))`, the
  named modeling assumption of the direct design, which is at every stake the
  e-factor sequence of those inputs (`efactorSeqOf_directInputs`).
- `anytime_typeI_le_rules`, `anytime_typeI_le_score_rules`: statements of
  the library, not of the specification, for a predictable policy, whose
  stakes are the host's stake rules and whose evidence the runtime evaluates
  through `evidenceWith` (Phase 1 and the stake-policies decision). Under a
  valid specification and the e-factor null of `efactorSeqOf s (fun i ω =>
  rule (prefixOf X i ω)) X` for every rule, the rule's stake at each step
  being the rule applied to the accepted prefix before it, the decision on
  `s.evidenceWith rules (prefixOf X n ω)` is `rejectNull` at some length with
  probability at most `alpha`; the evidence under the rules is the mean over
  the rules of their wealth processes (`Theory.evidenceWith_prefixOf_cast`),
  to which `Theory.measure_mean_crossing_le` applies. For a score design
  under `ScoreNull` and rules with stakes in `[0, 1]`, the rules applied to
  the accepted prefix are predictable (`Theory.measurable_comp_prefixInputs`)
  and `betFactor_efactorNull` gives the per-rule null; the constant grid is
  the case of constant rules (`StudySpec.evidenceWith_const`).
- `anytime_typeI_le_direct_rules`, `anytime_typeI_le_assigned_rules`:
  statements of the library, not of the specification, closing the
  stake-rule form for the two remaining designs, since the specification's
  `StakePolicy.predictable` is not design-specific. For the direct design
  the e-factor sequence over direct inputs is the host's e-factor process
  at every stake (`Theory.efactorSeqOf_directInputs`), so under
  `EFactorNull` of that process every rule is covered with no hypothesis on
  the rules. For the assigned design, under the hypotheses of
  `ipw_efactorNull` and rules with stakes in `[0, 1]`, the assigned input of
  every unit is measurable at its admission
  (`Theory.assignedInputs_measurable`), so each rule applied to the accepted
  prefix is predictable by `Theory.measurable_comp_prefixOf`, the form of
  `Theory.measurable_comp_prefixInputs` over an arbitrary input process
  (inputs carry the discrete σ-algebra and are countable,
  `Input.instMeasurableSpace` and `Input.instCountable`), and
  `ipw_efactorNull` gives the per-rule null.
- `ipw_efactorNull`: the exogeneity hypothesis is `AssignmentExogenous μ F A
  P Yc Yb` as defined above, on the measure; `CounterfactualNull` takes both
  arms' scores; `hf : 0 < f` is added, because `hfloor` alone allows `f ≤ 0`,
  where propensities may vanish and the weights are unbounded. `hfloor` is
  not a modeling assumption on the recorded propensities: the runtime records
  every propensity as `k / 2^53` with `0 < k < 2^53`
  (`propensity_pos_lt_one`), so `f = 1 / 2^53` serves for all of them, and
  the stored rows are checked by `propensitiesWithinFloor`
  (`sql/queries/check_propensities_within_floor.sql`, Phase 4); it is
  assumed only of the propensities not yet recorded. `hs : s.Valid`
  is added for `0 ≤ margin < bound`, and with it `hdesign : s.design =
  .assigned`, the design the theorem is about, of which the proof uses only
  that the design is not `direct` (where `betFactor_efactorNull` takes
  `s.design ≠ .direct` itself); `hΛ` and `[IsFiniteMeasure μ]` are added as
  under `betFactor_efactorNull`. The conclusion is `EFactorNull μ F
  (assignedEfactorSeq s Λ A P (observedScore A Yc Yb))`, Core's e-factor of
  the assigned input, which bets against `bound / min p (1 - p)`, and not
  the specification's `betFactor s.bound s.margin λ (ipwScore ...)`, which
  `betFactor_ipwScore_counterexample` refutes under this reading of the null
  (Phase 1). Because of that correction the conclusion is not the e-factor
  null of any `efactorSeq s Λ D'`, so it cannot enter the specification's
  form of `anytime_typeI_le`; it is `EFactorNull μ F (efactorSeqOf s Λ
  (assignedInputs A P (observedScore A Yc Yb)))` by definition, which at
  constant stakes is the hypothesis of the library's `anytime_typeI_le`, and
  `anytime_typeI_le_assigned` is the assigned design's anytime guarantee so
  obtained. The proof is the tower argument through `pastAndScores`: given
  the past and both arms' scores, the candidate arm has conditional
  probability the propensity, which cancels the weight of either arm
  (`Theory.condExp_ipwScore_observedScore`).
- `crossingIndex_expectation_le`: the specification's `hdrift` and `hδ :
  s.margin < δ` bound `μ[crossingIndex s D] ≤ waldBound s δ`. The library's
  statement goes through one component `stake` of the grid (`hstake : stake
  ∈ s.stakes.components`) with `hhalf : stake ≤ 1 / 2`, so that `x - x ^ 2 ≤
  log (1 + x)` applies to every log-increment, and with the positive growth
  rate `hgrowth : 0 < growthRate s δ stake`, the quantitative form of `hδ`,
  which it implies since every grid component is positive; `hδ` is dropped
  as redundant. `hs : s.Valid` and `hdesign : s.design ≠ .direct` are added
  for `0 ≤ margin < bound` and `0 < alpha < 1`; `hD : ∀ n, Measurable[F (n +
  1)] (D (n + 1))`, a modeling assumption on the probability model like the
  drift, is added so that the wealth processes are adapted and the crossing
  is a stopping time; `[IsProbabilityMeasure μ]` is added for optional
  stopping and the integral of a constant; `δ : ℝ`, and the drift hypothesis
  is written as `≤ᵐ[μ]` of functions. The expectation is Mathlib's Bochner
  integral of the truncated index cast to the reals, which is `0` on a
  function that is not almost everywhere strongly measurable; under `hD`
  the index is a stopping time of the adapted evidence process
  (`Theory.evidenceProcess_adapted`, `Theory.crossingIndex_isStoppingTime`)
  and hence measurable (`Theory.crossingIndex_measurable`), and it is
  bounded by `maxAdmitted`, so the expectation is that of an integrable
  function. The
  proof: the log-wealth of the component less the growth rate per admission
  is a submartingale (`Theory.logWealth_sub_growth_submartingale`), optional
  stopping at the first time, at most `maxAdmitted`, at which the
  component's wealth reaches `K / alpha` bounds the expected stopping time,
  and the evidence reaches `1 / alpha` no later than that
  (`Theory.crossingIndex_le_hittingBtwn`).
- `notCrossed_by_max_le`: the changes recorded under
  `crossingIndex_expectation_le` (the component `stake`, `hhalf`, `hs`,
  `hdesign`, `hD`, `δ : ℝ`, `[IsProbabilityMeasure μ]`), and further:
  `[StandardBorelSpace Ω]` is added because Mathlib's conditional
  sub-Gaussian machinery (`HasCondSubgaussianMGF`, `condExpKernel`) is
  stated for standard Borel spaces; `hmax : 2 * log (K / alpha) ≤
  maxAdmitted * growthRate s δ stake` is added in place of `hδ`, and
  `hgrowth` is not taken, since `hmax` implies `0 < growthRate` (`K / alpha
  > 1` for a valid specification, so the left side is positive). `hmax` is
  needed because the proof bounds the shortfall of the component's log-wealth
  below `log (K / alpha)` by the Azuma–Hoeffding inequality on the deviation
  `maxAdmitted * growthRate - log (K / alpha)` of the sum of its increments
  from their conditional means, which must be nonnegative to be a deviation
  and at least half of `maxAdmitted * growthRate` for the bound to take the
  form of a constant exponent times `maxAdmitted`; without a lower bound on
  `maxAdmitted` the constant-exponent form is false (with `maxAdmitted = 1`
  and `1 + stake < 1 / alpha` no crossing is possible, the probability is
  `1`, and the bound is below `1`). The growth rate is only a lower bound on
  the conditional mean log-increment, so a crossing can occur below the
  bound `hmax` names. The exponent is `azumaExponent s δ stake` as defined
  above; the event is the specification's with the constant grid's evidence
  in place of `evidence s (Λ n ω) (prefix D n ω)`, over the scored inputs of
  the score process, the paired design having the same evidence
  (`evidence_paired_eq_scored`). The proof centers each log e-factor at a version
  of its conditional mean, shows the centered increment conditionally
  sub-Gaussian by Hoeffding's lemma under the conditional expectation
  kernel (`Theory.hasCondSubgaussianMGF_sub_of_mem_Icc`), and applies the
  Azuma–Hoeffding inequality (`Theory.measureReal_sum_sub_ge_le`).
- `expected_falseRejections_le`: the count is `falseRejectionCount studies
  NullHolds X V` as defined above; the studies share one probability space,
  the account's, each with its own filtration `F i`, input process `X i` and
  verdict process `V i`; the null hypothesis is, for every study whose null
  holds, the per-component `EFactorNull` of `anytime_typeI_le` over its
  input process; `hvalid : ∀ i, (studies.get i).Valid` is added, for `alpha
  > 0` in the threshold and `alpha ≥ 0` in the bound; `[IsProbabilityMeasure
  μ]` is added; the sum is the specification's. The conclusion is not an
  inequality on one integral of the count but a domination: there is a
  measurable `g : Ω → ℝ≥0∞` with `ENNReal.ofReal (count ω) ≤ g ω` at every
  outcome and `∫⁻ g ∂μ ≤ ENNReal.ofReal (∑ alpha)`. Membership in a study's
  rejection set depends on the arbitrary verdict process through the
  verdicts holding, so without a measurability hypothesis on the verdicts
  the count need not be measurable; Mathlib's Bochner integral of a
  non-integrable function is `0`, which would make the specification's form
  trivially true exactly there, and Mathlib's `∫⁻` is the lower integral,
  the supremum over measurable simple minorants, which for a non-measurable
  count can be `0` while the count is `1` on a set of positive outer measure,
  so a bound on it alone can be uninformative. The domination bounds every
  reading of the expectation from above: the upper integral over measurable
  majorants, the lower integral (`Theory.lintegral_falseRejectionCount_le`,
  by `lintegral_mono`) and, when the count is measurable, the Bochner
  integral. The dominating function is `Theory.falseCrossingCount studies
  NullHolds X`, the sum of the indicators of the events that a study's null
  holds and its evidence reaches its threshold, each measurable
  (`Theory.falseCrossingCount_measurable`) and of probability at most the
  study's `alpha` (`Theory.measure_crossingSet_le`,
  `Theory.lintegral_falseCrossingCount_le`); the count is at most it at every
  outcome because rejecting requires the evidence to reach the threshold
  (`Theory.falseRejectionCount_le_falseCrossingCount`). The specification's
  form on the Bochner integral is `Theory.integral_falseRejectionCount_le`,
  under the added hypothesis that at every prefix length of every study the
  event that every submitted verdict holds is measurable, which makes each
  rejection set (`Theory.measurableSet_rejectionSet`) and the count
  measurable; it follows from the lower integral bound since the count is
  nonnegative.
- Helper lemmas of `Savi.Theory`: statements of the library, not of the
  specification. Casts and bounds of the core functions (`clip_cast`,
  `betFactor_cast`, `threshold_cast`, `betFactor_le_one_add`,
  `one_sub_le_betFactor`, `betFactor_le_two`, the `efactorSeq_*` bounds);
  measurability of rational-valued processes, of the e-factor sequences, of
  the assigned inputs (`assignedInputs_measurable`) and of functions of the
  accepted prefix of an input process and of a score design
  (`measurable_comp_prefixOf`, `measurable_comp_prefixInputs`); the
  wealth (`wealth_zero`, `wealth_succ`, `wealth_nonneg`,
  `wealth_stronglyMeasurable`, `wealth_bounded`, `wealth_integrable`,
  `condExp_wealth_succ_le`); the mean over components
  (`sum_supermartingale`, `mean_supermartingale`, `mixture_zero`,
  `mixture_nonneg`, `mixture_measurable`); the identities between the input
  processes' e-factor sequences and prefixes (`efactorSeq_eq_efactorSeqOf`,
  `efactorSeq_eq_efactorSeqOf_paired`, `assignedEfactorSeq_eq_efactorSeqOf`,
  `efactorSeqOf_directInputs`, `evidenceProcess_eq_evidenceProcessOf`,
  `prefixInputs_eq_prefixOf`, `evidence_paired_eq_scored`); the connection
  of the evidence process to the evidence over the accepted prefix under
  constant stakes and under stake rules, for an input process and for a
  score design (`prefixOf_zero`, `prefixOf_succ`,
  `componentWealth_prefixOf_cast`, `evidence_prefixOf_cast`,
  `evidenceProcessOf_eq_cast`, `componentWealthWith_prefixOf_cast`,
  `evidenceWith_prefixOf_cast`, and their `prefixInputs` instances); the
  pull-out of a predictable coefficient (`condExp_one_add_mul_sub_le`); the
  drift bounds (`log_one_add_ge_sub_sq`, `efactorSeq_pos`,
  `log_efactorSeq_le`, `log_one_sub_le_log_efactorSeq`,
  `growthRate_le_condExp_log`); the crossing set and its measure
  (`crossingSet`, `rejectionSet_subset_crossingSet`,
  `measurableSet_crossingSet`, `measurableSet_rejectionSet`,
  `measure_mean_crossing_le`, `measure_crossingSet_le`); the dominating
  count of the error budget and the bounds on the lower and the Bochner
  integral (`falseCrossingCount`, `falseCrossingCount_measurable`,
  `falseRejectionCount_le_falseCrossingCount`,
  `lintegral_falseCrossingCount_le`, `lintegral_falseRejectionCount_le`,
  `integral_falseRejectionCount_le`); the incompatibility of the
  specification's form of exogeneity with the library's
  (`assignmentExogenous_not_predictable`,
  `assignmentExogenous_not_of_ticket_predictable`); the adaptedness of the
  evidence process and the first crossing index as a stopping time and a
  measurable function (`evidenceProcess_adapted`,
  `crossingIndex_isStoppingTime`, `crossingIndex_measurable`); the
  log-wealth (`logWealth`) and its submartingale; and the Azuma–Hoeffding
  lemmas over the centered increments (`centeredIncrement`,
  `ae_ae_condExpKernel_eq_of_stronglyMeasurable`, `condExp_ae_eq_clip`, the
  latter named for the specification's `clip`, the operation
  `max a (min b ·)` it states).
- `expected_falseRejections_le_rules`: a statement of the library, not of
  the specification: the error budget over `falseRejectionCountWith studies
  NullHolds rules X V`, each study rejecting on the evidence under its own
  stake rules, under the per-rule e-factor null of `anytime_typeI_le_rules`
  for every study whose null holds, in the same domination form as
  `expected_falseRejections_le` with the dominating function
  `Theory.falseCrossingCountWith` and the crossing bound
  `Theory.measure_crossingSetWith_le`; the lower-integral and Bochner forms
  are `Theory.lintegral_falseRejectionCountWith_le` and
  `Theory.integral_falseRejectionCountWith_le`. It covers every study charged
  to the account, predictable policies included; `expected_falseRejections_le`
  is its instance at the constant rules of every grid.
- `anytime_typeI_le_paired_rules`: a statement of the library, the paired
  design's instance of `anytime_typeI_le_rules` over paired inputs, alongside
  the score, direct and assigned instances.
- `UniformTickets`: the specification names the host's entropy
  (`TicketSource`: tickets are integers in `[0, 2^53)`, drawn and stored at
  enrollment) and states no distribution for it. The library defines the
  modeling assumption `UniformTickets μ F T Yc Yb` as a structure over the
  ticket process `T : ℕ → Ω → Ticket`, `T n` the ticket drawn for unit
  `n + 1`: `measurable` (`T n` is measurable; tickets carry the discrete
  σ-algebra, `Ticket.instMeasurableSpace`), `uniform` (`μ.real {ω | (T n
  ω).value < k} = k / 2^53` for every `k ≤ 2^53`) and `indep` (`T n` is
  independent, `ProbabilityTheory.Indep`, of `pastAndScores F Yc Yb n`).
  Stored data cannot check it: the store holds one ticket per unit and
  nothing about the distribution it was drawn from.
- `AssignmentExogenous_of_uniformTickets`: the bridge from the runtime's
  write order to the theory's hypothesis, which an earlier form of the entry
  for `AssignmentExogenous` recorded as prose, is a theorem. Under
  `UniformTickets μ F T Yc Yb` on a probability measure, both arms' scores
  of every unit measurable, propensities `P n` measurable at time `n` and on
  the ticket grid (`∃ k ≤ 2^53, P n ω = k / 2^53`, which `propensity_grid`
  provides for the runtime's `propensity` and which on stored rows is the
  invariant `Store.Invariant.propensitiesOnGrid`, checkable as
  `propensitiesOnGrid`, of the Runtime layer), tickets `T n` measurable at
  time `n + 1`, and
  `A (n + 1) ω = armOf (P n ω) (T n ω)` (the invariant `arms_from_tickets`
  read as a statement about the processes), `AssignmentExogenous μ F A P Yc
  Yb` holds. The proof writes the indicator of the candidate arm as
  `∑_{k ≤ 2^53} 1{K = k} · 1{T n < k}` for the grid count
  `K = ⌊P n · 2^53⌋₊` (`armOf_ticket_bound`, `Theory.natFloor_of_grid`,
  `Theory.candidateIndicator_eq_sum`), pulls the
  `pastAndScores`-measurable `1{K = k}` out of the conditional expectation
  (Mathlib's `condExp_indicator`), evaluates `μ[1{T n < k} | pastAndScores]`
  as `k / 2^53` by independence (`Theory.condExp_indicator_of_indep`, from
  `ae_eq_condExp_of_forall_setIntegral_eq` and
  `Indep.indepSet_of_measurableSet`; Mathlib's `condExp_indep_eq` lives in
  `Mathlib.Probability.ConditionalExpectation`, outside the modules the
  library's Mathlib cache materializes) and sums back to `K / 2^53 = P n`
  (`Theory.condExp_candidateIndicator_eq`). The equality is exact because
  the propensity `k / 2^53` is the fraction of tickets below `k`, the
  tickets it assigns the candidate arm, which is why the runtime records
  propensities on the ticket grid. The measurability of both arms' scores is
  a hypothesis because Mathlib's conditional expectation given a σ-algebra
  not contained in the ambient one is `0`; `CounterfactualNull` supplies it.

## Phase 4: runtime

The runtime is written over the exact names of Core and Spec. Its modules are
`Savi.Runtime.Canonical`, `Digest`, `Store`, `Evaluate`, `Ops`, `Checks`,
`Invariant`, `Preservation` and `InMemory`. Throughout, `decide` inside
`namespace Savi` is Core's decision function, so every `Bool` test of a
proposition is written `Decidable.decide`. That a digest identifies one host
function across calls and restarts, the valuation for `scoreDigest` and the
stake rule for `StakePolicy.predictable`, is a named modeling assumption of
the layer: neither function is stored, so `valuationFixed` and
`evaluationsSound` check what the store carries, the digests and, under a
constant grid, the components.

- `digest`: the specification applies `digest pre` in `evaluate_cache_eq`
  and `resume_eq` without defining it. The library defines it as SHA-256
  (`Digest.ofBytes`, pg-lean's pure primitive) of `Canonical.inputs pre`, the
  self-delimiting byte encoding of the per-unit inputs. Collision freedom of
  SHA-256 is the named modeling assumption wherever an equality of digests
  stands for an equality of prefixes. The encoding is self-delimiting by
  construction (every value a length-prefixed byte string or a concatenation
  of such, every constructor tagged by its name, every list prefixed by its
  length); that it is injective is a property of the encoder stated in its
  module comment and not proved as a theorem of the library.
- `specificationDigest`: the specification names the column
  `specification_digest` (section 5) and defines no function producing it.
  The library defines it as SHA-256 of `Canonical.studySpec s`, the encoding
  of the thirteen fields of the specification in declaration order.
- `acceptedPrefix`: the specification applies `acceptedPrefix adm` without
  defining it. The library defines it as the admissions ordered by position,
  by stable insertion (`insertByPosition`), so that the accepted prefix is
  read from the admission rows in any row order.
- `acceptedPrefix_append`: takes the hypothesis
  `h : ∀ b ∈ adm, b.position ≤ a.position`. Since `acceptedPrefix` orders
  admissions by position, the equation is false for an admission whose
  position precedes one already present; `admit` appends at position equal
  to the count of admissions, which satisfies the hypothesis
  (`Store.Invariant.admissionsDense`). `mem_acceptedPrefix`,
  `length_acceptedPrefix`, `mem_insertByPosition`, `length_insertByPosition`
  and `insertByPosition_eq_append` are statements of the library.
- `evaluate`: the specification's `evaluate s pre` is `StudySpec.evaluate s
  rules pre`, under the `StudySpec` namespace like `StudySpec.evidence`, with
  the stake rules explicit per the stake-policies decision: one component
  wealth per rule, each `componentWealthWith`. `evidenceOf` (the mean of
  stored components), `continueWealth`, `foldFrom`, `Cache`,
  `Evaluation.cache`, `evaluateWith` and `continueFrom` are declarations of
  the library; `StudySpec.length_evaluate`, `evidenceOf_evaluate`,
  `StudySpec.componentWealthWith_continue`, `foldFrom_nil`,
  `foldFrom_evaluate`, `evaluateWith_eq_foldFrom`, `continueFrom_eq_foldFrom`
  and `evaluateWith_eq_of_sound` are statements of the library; the two
  `_eq_foldFrom` statements say that an entry matching by length, digest and
  component count is continued whatever its components, so that the cached
  path being taken is a checked fact and not only a tested one.
- `evaluate_cache_eq`: `evaluateWith c s rules pre` takes the rules. The
  specification's equation `evaluateWith c s pre = evaluate s pre` needs a
  hypothesis the specification does not state, that the entry's components
  are the component wealths after the prefix (`c.components = s.evaluate
  rules pre`): a cache entry's length and digest select the cached path,
  they do not determine its components. Under that hypothesis, however, the
  specification's length and digest hypotheses are inert: both branches of
  `evaluateWith` return the full fold, so the equation says nothing about
  the cache being consulted. The theorem is therefore stated as a
  conjunction under the specification's hypotheses `hl`, `hd` and the
  component count `hn : c.components.length = rules.length`: first,
  `evaluateWith c s rules pre = c.components`, the entry is used whatever
  its components (false on the other branch for components that are not
  the fold, so `hl` and `hd` are load-bearing here), and second, under the
  soundness hypothesis, the specification's equation. The cached-path fact
  for an entry of a shorter prefix is `evaluateWith_eq_foldFrom`;
  `evaluateWith_eq_of_sound` is the form the runtime uses, with a cache
  entry of a shorter prefix, and `prefixWealth_eq_evaluate` states that on
  a store with the invariant the components `evaluate` reads through the
  latest stored evaluation are the full fold under a constant grid, so that
  on the executable path the soundness hypothesis is derived from the
  invariant, not assumed.
- `resume_eq`: the same additions and the same conjunction (`rules`, `hn`,
  the cached-path conjunct `continueFrom s rules e pre rest = foldFrom s
  rules e.components pre rest`, and the specification's equation under the
  soundness hypothesis `e.components = s.evaluate rules pre`), for the
  reason given under `evaluate_cache_eq`: under the soundness hypothesis
  both branches of `continueFrom` return the full fold of `pre ++ rest`
  (`foldFrom_evaluate`), so the specification's length and digest
  hypotheses bind only the first conjunct, which is
  `continueFrom_eq_foldFrom`. `continueFrom s rules e pre rest` takes the
  drained prefix `pre` because a stake rule reads the accepted prefix
  before each later step. `resume_components_eq` states that on a store
  with the invariant, for a registered study with a constant grid, the
  components `Store.resume` returns are the full fold of the accepted
  prefix on each of its branches: the stored row returned, the row
  continued, or the prefix replayed from scratch.
- `evaluation_binds_spec`: an evaluation row has no specification digest
  column (schema, section 5). Stated as: under `Store.Invariant`, every
  evaluation row names a registered study whose specification digest is the
  digest of its registered specification. The hypothesis `hst :
  st.Invariant` stands for the write order, as under
  `admit_excludes_disjoint`; the two fields the proof reads,
  `Store.Invariant.evaluationsRegistered` and
  `Store.Invariant.specificationDigests`, are decidable from stored data, so
  for a persisted store the checkable form is the shipped check
  `specificationDigestsRecorded`
  (`sql/queries/check_specification_digests_recorded.sql`): the study row
  an identity finds has as its `specification_digest` the digest of its
  registered specification, and an identity that finds no study row has no
  evaluation. The check is keyed on the study row, not on the evaluations,
  so that a study row with a wrong digest fails it before any evaluation
  is stored. `evaluation_binds_spec_of_check` is its unfolding, the same
  statement on a store that passes it, and
  `specificationDigestsRecorded_of_invariant` shows a store the operations
  built passes it. `specification_immutable`
  states the "no update path except status" side: after every operation the
  study row keeps its identity, specification, specification digest and
  score digest. `terminal_set_once` states the "terminal evaluation set once"
  side: for the study row an identity finds, no operation changes its
  terminal evaluation once set.
- `arms_from_tickets`: takes the hypothesis `armsFromTickets st s.id = true`,
  the shipped check (`sql/queries/check_arms_from_tickets.sql`), in place of
  the unstated write order, and is its unfolding; the write-order guarantee
  is `Store.Invariant.armsFromTickets`, carried by `Store.Invariant.step`,
  and `armsFromTickets_of_invariant` shows a store the operations built
  passes the check.
- `propensities_on_grid`: a statement of the library, not of the
  specification, and the companion of `arms_from_tickets` that the
  exogeneity chain needs: on a store passing the shipped check
  `propensitiesOnGrid` (`sql/queries/check_propensities_on_grid.sql`),
  every recorded propensity is `k / 2^53` for a natural `k` with
  `0 < k < 2^53`, the grid form `AssignmentExogenous_of_uniformTickets`
  (Phase 3) takes as its hypothesis `hgrid`. The arm rule `armOf p t` at an
  off-grid propensity `p` assigns the candidate arm to `⌊p · 2^53⌋` of the
  `2^53` tickets, so under uniform tickets its conditional probability is
  `⌊p · 2^53⌋ / 2^53 ≠ p` and the inverse-propensity weights are biased;
  `armsFromTickets` and `propensitiesWithinFloor` accept such a row. The
  check decides `k = (p · 2^53).num.toNat`, `0 < k < 2^53` and
  `p = k / 2^53`, which the query evaluates as the numerator times `2^53`
  being divisible by the denominator with the quotient inside
  `(0, 2^53)`. The write-order guarantee is
  `Store.Invariant.propensitiesOnGrid`, carried by `Store.Invariant.step`
  from `propensity_grid` at `enroll`, and `propensitiesOnGrid_of_invariant`
  shows a store the operations built passes the check.
- `admit_excludes_disjoint`: takes the hypothesis `hst : st.Invariant`,
  because disjointness is a property the runtime's write order maintains
  (`Store.Invariant.admittedNotExcluded`, carried by `Store.Invariant.step`)
  and is false for an arbitrary `Store` value. For a persisted store the
  checkable form is the shipped check `admittedNotExcluded`
  (`sql/queries/check_admitted_not_excluded.sql`):
  `admit_excludes_disjoint_of_check` is its unfolding, the same statement on
  a store that passes it, and `admittedNotExcluded_of_invariant` shows a
  store the operations built passes it.
- `terminal_absorbing`: takes the hypothesis `hst : st.Invariant`, for the
  reason given under `admit_excludes_disjoint`: the absorption is carried by
  `Store.Invariant.active` and `Store.Invariant.terminal`. The shipped check
  is `evaluationsAbsorbing` (`sql/queries/check_evaluations_absorbing.sql`);
  `terminal_absorbing_of_check` is its unfolding, and
  `evaluationsAbsorbing_of_invariant` shows a store the operations built
  passes it.
- `terminal_absorbing` semantics: `enroll`, `score` and `admit` continue after
  a terminal decision; `evaluate` on a terminal study recomputes the
  components and evidence on the current accepted prefix, repeats the
  terminal evaluation's decision and stores the row when the prefix has
  grown, and refuses with `alreadyEvaluated` when a row at the current prefix
  length exists. That refusal keys on the prefix length alone, as
  `Store.Invariant.evaluationsDistinct` states, which is stricter than the
  schema's unique key `(study_id, prefix_length, runtime_digest)`: the key
  admits a second row at one prefix length under another `runtime_digest`,
  written by another build of the library, and neither
  `Store.Invariant.evaluationsDistinct` nor `Store.Invariant.evaluationsRuntime`
  holds on such a store. Whether the PostgreSQL store refuses the second row
  or the invariant is relaxed to the schema's key is decided in the
  persistence layer. Section 7 gates none of those calls on status,
  and the theorem presupposes rows stored after the terminal one. A row
  stored after the terminal one repeats its decision whatever the verdicts it
  stores, so `rejectNull_implies_verdicts` and `rejectNull_implies_window`
  bind the rows of an active study and the terminal row, which decide by
  `StudySpec.decide` on their own prefix length, evidence and verdicts
  (`Store.Invariant.evaluationsDecided`), and not the rows repeating the
  terminal decision. In consequence a `vetoed` decision at prefix length
  `n` is never re-evaluated at `n` when the conditions later hold: further
  admissions only repeat it. The two readings that would keep every stored
  row under the decision function, refusing `evaluate` on a terminal study
  or storing the terminal row's verdicts with the repeated decision, are
  not taken: the first gates a call section 7 does not gate and leaves
  `terminal_absorbing` with nothing to state, and the second stores
  verdicts other than the ones the host submitted, which section 3 says
  are stored verbatim. The verdicts row of section 6 (rejecting the null
  requires every registered condition to hold) therefore binds the rows
  `Store.Invariant.evaluationsDecided` names, and the shipped check
  `evaluationsDecided` (`sql/queries/check_evaluations_decided.sql`) holds
  a persisted store to exactly those rows, excluding the rows of a terminal
  study other than its terminal evaluation, which repeat its decision.
  `evaluationsDecided_of_invariant` shows a store the operations built
  passes it.
- `enroll`, `admit` (exclusion rules by scope): section 7 has `Admit` apply
  the registered exclusion rules by scope and append the exclusion row, and
  `Enroll` write the enrollment row only. The library applies the
  enrollment-scope rule in `enroll`, from the enrollment data, and appends
  its exclusion row there, because `EnrollmentData` is not persisted (the
  schema of section 5 has no column for it) and `admit` takes no data
  (section 3's `Runtime.admit`). `admit` reports such an exclusion without
  change and applies only the baseline-scope rule before appending an
  admission or an exclusion. The two repeats of `admit` differ: for an
  excluded unit it appends nothing and reports the stored rule again, the
  reading of section 3's "else the rule" on stored data, while for an
  admitted unit it refuses with `alreadyAdmitted`, because reporting `none`
  again would be indistinguishable from a second admission, which the
  unique key `(study_id, unit_id)` of `admissions` (section 5) refuses. An exclusion naming a rule not registered with
  the scope it was applied in is refused (`Error.unregisteredRule`), by
  `enroll` for the enrollment scope and by `admit` for the baseline scope.
  `admit` applies the baseline-scope rule only after the unit's rows yield
  its input (`inputOf`), so under `paired` a unit is excluded by its
  baseline outcome only once its candidate outcome is also scored; section 7
  applies the rules by scope and then appends, and implies completeness
  only for an admission. The order keeps one precondition for both rows
  `admit` appends, so that an exclusion, like an admission, is written only
  for a unit whose scoring is finished and `scoresIncomplete` tells the host
  to finish it first; the scope is enforced by the type of
  `Valuation.excludeByBaseline` either way.
- `register`, `enroll`, `score`, `admit`, `evaluate` (refusals section 7
  does not state): `register` refuses a specification whose `scoreDigest`
  is not the host's valuation's (`scoreDigestMismatch`), so that `score`'s
  check is against a digest the study was registered with; `enroll` and
  `admit` refuse a host valuation whose digest is not the study's
  (`scoreDigestMismatch`), as `score` does, because the exclusion rules
  they apply are the valuation's functions and the digest identifies the
  valuation as a whole (section 3), so that a host running another
  valuation under the same rule names cannot exclude a unit; `register`
  refuses a
  charge that would take an account's charges over its bound
  (`budgetExceeded`), which no constraint of the schema (section 5) implies,
  the `error_budgets.bound` column having no check against the sum of the
  account's charges, and which `Store.Invariant.chargesBounded` and the
  bound on the expected number of false rejections across the account
  (section 2, `expected_falseRejections_le`) need; `score` and `admit` refuse
  a unit that is not selected (`notSelected`), since only selected units are
  scored and admitted; `evaluate` refuses a verdict list that does not name
  every registered condition exactly once (`verdictsMismatch`), where the
  specification's `decide` accepts any list. Each strengthens section 7 and
  the service layer mirrors it. The remaining refusals mirror a constraint
  of the schema (section 5) or a row of the table of section 6:
  `duplicateStudy` the primary key of `studies`; `unknownStudy` the foreign
  key from every other table to `studies`; `unknownAccount` the foreign key
  from `error_budget_charges` to `error_budgets`; `duplicateUnit` the unique
  key `(study_id, unit_id)` of `enrollments`; `notEnrolled` the foreign key
  from `scores`, `admissions` and `exclusions` to `enrollments`, the
  exogeneity row of section 6 ("a score row cannot exist without its
  enrollment row"); `armRequired` and `armNotAllowed` the `scores.arm`
  column, "null except `paired`"; `alreadyScored` the unique key
  `(study_id, unit_id, arm)` of `scores`; `alreadyAdmitted` the unique key
  `(study_id, unit_id)` of `admissions`; `scoresIncomplete` the admissions
  row of section 6 ("every admitted unit is enrolled and scored");
  `duplicateEvaluation` the primary key of `evaluations`; and
  `alreadyEvaluated` the unique key of `evaluations`, stricter than it as
  recorded under `terminal_absorbing` semantics.
- `Runtime.read : StudyId → m StudyView`: the specification's `m Study` is
  read as the study with its relations (section 7: "the specification,
  enrollments, scores, admissions, exclusions, evaluations and verdicts");
  `Study` is the row.
- `Runtime.resume`: returns the latest stored evaluation when its length and
  digest are those of the current accepted prefix, and otherwise an
  evaluation of the current accepted prefix rebuilt by replay, with an
  identity drawn from the host's tickets, its components continued from the
  latest stored evaluation
  through `continueFrom` or rebuilt from scratch, the latest verdicts, and
  the terminal decision when the study is terminal and `continue` otherwise.
  The rebuilt evaluation is not stored, so its identity names no stored row:
  it decides nothing without the host's verdicts, and storing it would make
  the next `evaluate` at that prefix `alreadyEvaluated`. Section 7 restores
  "from the latest evaluation whose digest matches the stored prefix"; the
  library consults the latest stored evaluation alone, the row of greatest
  prefix length, and when that row does not match the prefix it claims,
  `continueFrom` replays the whole prefix from scratch rather than from an
  earlier row that matches. Under the invariant the latest row always
  matches the prefix it claims (`Store.Invariant.evaluationsPrefix`), so on
  a store the operations built the two readings coincide; that the
  components returned are the full fold is stated for a constant grid
  (`resume_components_eq`), whose rules are stored, and for a predictable
  policy rests on the modeling assumption at the head of this section that
  the host supplies the same rule under the same digest.
- `Evaluation`: gains `id` and `runtimeDigest`, the schema's columns.
  `Store` accessors take the study identity; `Store.scores st id unit` is
  per unit, the specification's `st.scores s.id a.unit`; `Store.scoreDigest`
  is `Option Digest`, so `valuationFixed` compares with `some`.
- `Store`: the ten relations are eight lists of rows, each row of a per-study
  relation paired with its study; evaluation components and verdicts are
  nested in `Evaluation` and read through the derived relations
  `Store.evaluationComponents` and `Store.verdicts`. `Store.initial budgets`
  holds the error budget accounts, which exist before any operation and
  which no operation creates. `Study`, `Score`, `Admission`, `Exclusion`,
  `ErrorBudget` and `ErrorBudgetCharge` are the row structures of
  `studies`, `scores`, `admissions`, `exclusions`, `error_budgets` and
  `error_budget_charges`, and the accessors `Store.rowsOf`, `Store.study`,
  `Store.enrollments`, `Store.enrollment`, `Store.studyScores`,
  `Store.scores`, `Store.admissions`, `Store.exclusions`,
  `Store.evaluations`, `Store.scoreDigest`, `Store.evaluation`,
  `Store.evaluationComponents`, `Store.verdicts`, `Store.latestEvaluation`,
  `Store.excluded`, `Store.admitted`, `Store.charged` and `Store.budget`
  read them.
  `Store.mem_rowsOf`, `rowsOf_append`, `study_eq_some`, `study_eq_none`,
  `enrollment_eq_some`, `enrollment_eq_none`, `mem_scores`,
  `latestEvaluation_mem`, `excluded_eq_none`, `excluded_eq_some`,
  `admitted_eq_false`, `evaluation_eq_some`, `evaluation_eq_none`,
  `budget_eq_some`, `charged_append`, `find?_append_singleton_of_isSome`,
  `inputOf_append`, `scoresComplete_of_inputOf`, `scoresComplete_append`,
  `eq_of_nodup_map`, `find?_eq_some_of_nodup_map` and
  `length_filterMap_of_isSome` are statements of the library about the
  accessors and the lists beneath them. The roadmap's "abstract `Store`
  interface" is this concrete structure, and `Runtime` is the only
  abstraction, over the host's monad. A PostgreSQL instance of `Runtime`
  therefore either reads a study's rows and the error budgets into a
  `Store` value, runs the transitions of `Savi.Runtime.Ops` on it and
  writes back the rows they append and the `markTerminal` update, in which
  case `Store.Invariant.step` and the `_preserved` theorems cover the
  executed path, or restates the transitions in SQL, in which case they
  cover none of it and the shipped checks are what holds the persisted
  store to the invariant.
- `inputOf` (`paired`): the input is the difference of the two stored
  per-arm clipped values, `clip bound c - clip bound b`, which `efactor`
  then clips once more through `betFactor`; the specification's
  `pairedScore` is the difference of the two raw values, clipped once. The
  schema stores "the clipped score" per arm row and no raw value, so the
  runtime reads what the schema keeps. The two differ when an outcome's
  magnitude exceeds the bound: with bound `2`, candidate `3` and baseline
  `1`, the specification's score is `2` and the library's is `1`. The
  anytime guarantee of a paired study run through the runtime is therefore
  `anytime_typeI_le_paired` at `D n = clip bound c_n - clip bound b_n`, the
  difference of the stored clipped per-arm values, and its named modeling
  assumption is `ScoreNull` on that difference, not on the difference of the
  raw values. Under `assigned` the input pairs the enrollment's recorded arm
  and propensity with the host's single score; that the host scored the
  outcome produced under the recorded arm (the theory's `observedScore`) is
  a modeling assumption at the host boundary, named on `inputOf`.
- `enrollmentsDense`, `admissionsScored`, `valuationFixed`: `Bool` through
  `Decidable.decide`. `admissionsDense`, `armsFromTickets`,
  `propensitiesWithinFloor`, `propensitiesOnGrid`, `selectionRecorded`,
  `inputsComplete`, `admittedNotExcluded`, `evaluationsAbsorbing`,
  `evaluationsSound`, `specificationDigestsRecorded`, `evaluationsDecided`,
  `scoresBounded`, `budgetsDistinct` and `budgetsNonneg` are predicates of
  the library, each with its query (`sql/queries/check_<name>.sql`, phase
  5), and each holds on a store with the invariant (its `_of_invariant`
  theorem). `inputsComplete` (every admission of a study contributes one
  input, `(inputs st s).length = (st.admissions s.id).length`) is the
  checkable form of `inputs_length`: `admissionsScored` decides
  `scoresComplete`, which under `assigned` is weaker than the input being
  defined, since the input also needs the enrollment's arm and propensity,
  so an admitted `assigned` unit whose enrollment records neither passes
  `admissionsScored` and `armsFromTickets` and is dropped from `inputs`;
  `inputsComplete` refuses such a store. `evaluationsDecided` is the
  checkable form of `Store.Invariant.evaluationsDecided`, the rows the
  verdicts row of section 6 binds, as recorded under `terminal_absorbing`
  semantics; `scoresBounded` is the checkable form of
  `Store.Invariant.scoresBounded`, the scores row of section 6 ("e-factors
  nonnegative", the hypothesis `hdirect` of `efactor_nonneg` on stored
  `direct` rows) together with the clip on entry of every other design.
  The query of `specificationDigestsRecorded` must rebuild the canonical
  encoding and the SHA-256 of the registered specification in SQL.
  `evaluationsSound` rechecks
  the components of a constant grid only: a predictable policy's rules are
  the host's, not stored. Its query must rebuild the canonical encoding, the
  SHA-256 of every claimed prefix and the exact fold in SQL, so it is
  materially heavier than the other checks.
- `runtimeDigest`: the digest of the module name and version
  (`runtimeVersion`, `"lean-savi 0.1.0"`), not of a compiled binary, which
  the library cannot read; the schema's comment "identity of the library
  build" is read so.
- `sha256_size`: a statement of the library, that pg-lean's `sha256` yields
  32 bytes, which `Digest.ofBytes` needs. It is proved by unfolding pg-lean's
  definition at the pinned commit.
- `StakePolicy.predictable`: `register` refuses with `stakeRuleMismatch`
  unless `host.stakeRule` carries the policy's digest and at least one
  component; `enroll` (for the propensity), `evaluate` and `resume` refuse
  likewise without it. A rule without a component is refused as a constant
  grid without an exponent is (`StudySpec.Valid.stakes`): the evidence over
  no component is `0`, so such a study could never reject. That the host
  supplies the same component functions under the same digest across calls
  and restarts is the modeling assumption named at the head of this section;
  `Store.Invariant.evaluationsComponents` and `evaluationsSound` therefore
  cover constant grids only.
- `Host`: the specification's `Valuation` plus the optional `StakeRule`
  (stake-policies decision). `Host.rules?` gives a study's stake rules under
  the host.
- `score`: requires an arm under `paired` (`armRequired`) and refuses one
  under every other design (`armNotAllowed`), so that the stored arm is
  `none` except under `paired`, as the schema's `scores.arm` column reads;
  the specification's `Score(study, unit, arm, value)` "refuses a value
  digest other than the study's" is the check `host.valuation.digest =
  s.scoreDigest`, since the runtime is built over the host's valuation.
- `Store.assignment` (`enroll`): records an arm and a propensity only for a
  comparative design, `assigned` or `paired` with an allocation, as section
  3 marks `Enrollment.arm` "comparative designs only" and section 7 has
  `Enroll` compute them "for comparative designs". `StudySpec.Valid` permits
  an allocation under `scored` and `direct`; such an allocation is
  registered and never read. The evidence of the accepted prefix, the state
  of `propensity`, is read through `prefixWealth` for every comparative
  enrollment, a fixed allocation included, whose propensity does not depend
  on it; so `enroll` on a comparative study with a predictable stake policy
  refuses `stakeRuleMismatch` without the host's stake rule whatever the
  allocation, as `evaluate` and `resume` do.
- `Store.Invariant`: states, beyond the invariants the specification's table
  names, the fields the preservation proof needs: `enrollmentsRegistered`,
  `scoresEnrolled`, `exclusionsEnrolled` and `evaluationsRegistered` (every
  row names a registered study, so that a newly registered study has no
  rows), `armsWithPropensity` (an arm is recorded exactly when a propensity
  is, which `armsFromTickets` checks), `propensitiesRecorded` (every
  recorded propensity lies in `(0, 1)` and inside an adaptive floor, from
  `propensity_pos_lt_one` and `allocation_within_floor`, so that
  `efactor_assigned_nonneg`'s hypothesis on stored `assigned` inputs and the
  enrollments row of section 6 reach stored rows), `propensitiesOnGrid`
  (every recorded propensity is `k / 2^53` with `0 < k < 2^53`, from
  `propensity_grid`, the grid form recorded under `propensities_on_grid`),
  `evaluationsDecided`
  (every row of an active study and the terminal row decide by
  `StudySpec.decide`), `evaluationIdsDistinct` (the schema's primary key on
  evaluations, which the terminal decision lookup by identity needs),
  `budgetsDistinct` and `budgetsNonneg` (the accounts' distinct identities
  and nonnegative bounds, which the budget check by `find?` and
  `chargesBounded` need), and the distinctness, density, bound and
  terminal-decision fields listed in the structure. On a persisted store,
  that the rows were written by the operations is the named modeling
  assumption whose checkable consequences are the shipped `Bool` predicates.
  `Store.Invariant.evaluationsRuntime` ties the invariant to the one build
  constant `runtimeDigest`: a persisted store holding rows written by
  another version of the library never satisfies `Store.Invariant`, and only
  the `_of_check` forms (`evaluation_binds_spec_of_check`,
  `admit_excludes_disjoint_of_check`, `terminal_absorbing_of_check`) and the
  other shipped checks apply to it. What discharges each field on a
  persisted store, a shipped check or a constraint of the schema of section
  5, and which fields remain obligations of the persistence layer:
  `studiesDistinct` the primary key of `studies`; `studiesValid` an
  obligation, decidable by `StudySpec.validate` on the stored
  specification; `specificationDigests` the check
  `specificationDigestsRecorded`; `scoreDigests` the check
  `valuationFixed`; `statusTerminal` an obligation, the schema constraining
  `status` and `terminal_evaluation` separately; `enrollmentsRegistered`,
  `evaluationsRegistered` and the enrollment part of `scoresEnrolled`,
  `admissionsEnrolled` and `exclusionsEnrolled` the foreign keys to
  `studies` and to `enrollments`, the selected part of `scoresEnrolled`
  and `admissionsEnrolled` an obligation; `enrollmentsDense` the check
  `enrollmentsDense`; `unitsDistinct`, `admissionsDistinct`,
  `exclusionsDistinct`, `scoresDistinct`, `evaluationIdsDistinct`,
  `chargesDistinct` and `budgetsDistinct` the unique and primary keys of
  their tables, `budgetsDistinct` also the check `budgetsDistinct`;
  `selectionRecorded` the check `selectionRecorded`; `armsWithPropensity`
  and `armsFromTickets` the check `armsFromTickets` (the schema also
  constrains `arm` and `propensity_numerator` to be null together);
  `propensitiesRecorded` the check `propensitiesWithinFloor`;
  `propensitiesOnGrid` the check `propensitiesOnGrid`; `scoresBounded` the
  check `scoresBounded`; `admissionsDense` the check `admissionsDense`;
  `admissionsScored` the checks `admissionsScored` and `inputsComplete`;
  `admittedNotExcluded` the check `admittedNotExcluded`;
  `evaluationsDistinct` the unique key `(study_id, prefix_length,
  runtime_digest)` of `evaluations`, weaker than the field as recorded
  under `terminal_absorbing` semantics; `evaluationsPrefix`,
  `evaluationsEvidence` and `evaluationsComponents` the check
  `evaluationsSound`; `evaluationsRuntime` no check, by design as above;
  the repetition part of `active` and `terminal` the check
  `evaluationsAbsorbing`, that the terminal identity names a stored row the
  foreign key from `studies.terminal_evaluation`, and that the terminal row
  decides other than `continue` while the rows of an active study and of
  shorter prefixes decide `continue` an obligation; `evaluationsDecided` the
  check `evaluationsDecided`; `budgetsNonneg` the check `budgetsNonneg`;
  `chargesAccounts` and the study part of `chargesRegistered` the foreign
  keys of `error_budget_charges`, its `alpha` and account parts an
  obligation; and `chargesBounded` an obligation, as recorded under
  `register`'s `budgetExceeded`.
- Obligations of earlier phases discharged here: the equation between the
  stored `Enrollment.selected` and `selected s ticket` left to this layer
  under `selection_deterministic` (Phase 2) is `Store.Invariant.selectionRecorded`,
  checkable as `selectionRecorded`; the equation `A = armOf P T` over stored
  tickets that `AssignmentExogenous_of_uniformTickets` (Phase 3) consumes is
  `Store.Invariant.armsFromTickets`, checkable as `armsFromTickets`, and
  the grid form of the propensities it consumes (`hgrid`: `P n ω = k / 2^53`
  with `k ≤ 2^53`) is `Store.Invariant.propensitiesOnGrid`, checkable as
  `propensitiesOnGrid` and unfolded by `propensities_on_grid`, which gives
  `0 < k < 2^53`; the binding of a
  predictable policy to the host's stake rule at registration (Phase 2,
  `StakeRule`) is `register`'s `stakeRuleMismatch`. The write order the
  exogeneity of section 6 rests on is stated as theorems rather than read
  from the code: `score` refuses a unit without an enrollment row
  (`notEnrolled`), the arm of an `assigned` input is read from the
  enrollment row and never from the host (`armNotAllowed`, `inputOf`), the
  propensity and arm are written in the enrollment row from the accepted
  prefix at enrollment (`Store.assignment`), `enrollment_persists` states
  that every enrollment row before an operation is an enrollment row after
  it, so that with `Store.Invariant.unitsDistinct` the row a unit's identity
  finds is the row written for it, and
  `acceptedPrefix_persists` that under the invariant no operation shortens
  or reorders the accepted prefix; so the propensity of a unit is fixed
  before any score of the unit exists and stays as written. That the score
  the host supplies for an `assigned` unit is the score of the outcome
  produced under the recorded arm is a modeling assumption at the host
  boundary, named on `inputOf`: the runtime never sees the outcome.
- `Store.Invariant.initial`: takes `hd : budgetsDistinct (Store.initial
  budgets) = true` and `hn : budgetsNonneg (Store.initial budgets) = true`,
  two `Bool` predicates over the store (`sql/queries/check_budgets_distinct.sql`,
  `sql/queries/check_budgets_nonneg.sql`). Without them the statement is
  false: an account with a negative bound violates `chargesBounded` before
  any charge, and two accounts with one identity let `register` check one
  bound while `chargesBounded` states both.
- `admissionsScored_preserved`, `terminal_set_once`: take `hs : st.study s.id
  = some s`, that `s` is the study row its identity finds. It is a side
  condition binding the argument `s` to a row, not a hypothesis on the
  store's content, so it is not a shipped predicate; under the invariant it
  is `Store.Invariant.study_of_mem`. Without it `admissionsScored_preserved`
  is false: for a `Study` value with the identity of a registered `scored`
  study but the design `paired`, `admit` appends an admission whose single
  score row is complete for `scored` and incomplete for `paired`.
  `enrollmentsDense_preserved` and `valuationFixed_preserved` hold without
  any hypothesis.
- `Error`, `Step`, `Status`, `EvaluationId`, `Study.registered`, `Study.spec`
  (the specification's `s.spec`, an abbreviation of `Study.specification`),
  `verdictsMatch`, `prefixWealth`, `Store.assignment`,
  `Store.baselineExclusion`, `Store.decisionOf`, `Store.markTerminal`,
  `singleScore?`, `baselineScore?`, `candidateScore?`, `scoresComplete`,
  `inputOf`, `inputs`, `StudyView`, `hexDigits`, `uuidOfTickets`,
  `StudyId.ofTickets`, `EvaluationId.ofTickets`, `InMemory` and its helpers,
  `Digest.ofBytes`, `Digest.toHex`, `Digest.ofHex?`, `runtimeVersion` and the
  encoders of `Savi.Canonical` (`bytes`, `string`, `nat`, `int`, `rat`,
  `bool`, `digest`, `list`, `option`, `arm`, `design`, `input`, `inputs`,
  `verdict`, `selection`, `allocation`, `exclusionScope`, `exclusionRule`,
  `condition`, `stakePolicy`, `accountId`, `studySpec`): declarations of the
  library, not of the specification.
- `inputs_length`, `prefixWealth_eq_evaluate`, `resume_components_eq`,
  `Store.Invariant.study_of_mem`, `Store.Invariant.enrollment_of_mem`,
  `Store.Invariant.step`, `Store.Invariant.initial`,
  `specification_immutable`, `terminal_set_once`, `enrollment_persists`,
  `acceptedPrefix_persists`, `evaluation_binds_spec_of_check`,
  `admit_excludes_disjoint_of_check`, `terminal_absorbing_of_check`,
  `propensities_on_grid` and the seventeen `*_of_invariant` theorems of the
  predicates: statements of the library.

## Phase 5: persistence

The persistence layer is written over the exact schema of section 5 and the
names of the Runtime layer. Its modules are `Savi.Store.Basic`, `Decimal`,
`Hex`, `Codec`, `Json`, `Load`, `Write`, `Postgres` and `Check`, over the
migrations under `sql/migrations` and the queries under `sql/queries`, from
which the Bazel rule `lean_pg_library` of lean-pgx generates the checked
library `SaviDb`. Each entry names what differs from the literal section 5
or section 7 and why.

- Schema qualification: the ten tables live in the schema `savi`
  (`create schema savi`, migration 0001), because the generator requires
  every schema it models to be named explicitly. The table and column names
  are the specification's under that schema.
- Enumerated types: the three closed sets the specification writes as
  `check (status in ('active', 'terminal'))`, `check (arm in ('baseline',
  'candidate'))` and `check (decision in (...))` are the enumerated types
  `savi.study_status`, `savi.arm` and `savi.decision` with exactly the
  specification's labels (migration 0001). PostgreSQL renders a text `in`
  list as `= any (array[...])`, which the generator's constraint parser
  rejects; an enumerated column refuses every other value as the check
  would. The generated library derives the inductives
  `SaviDb.Types.SaviStudyStatus`, `SaviArm` and `SaviDecision`, converted by
  `Status.toDb`/`ofDb`, `Arm.toDb`/`ofDb` and `Decision.toLabel`/`ofLabel`
  with their round trips.
- Triggers in place of checks: the generator models no comparison of
  `numeric` columns and no Boolean equality of null tests, so
  `check (x_denominator > 0)` on `scores`, `evaluations`,
  `evaluation_components`, `error_budgets` and `error_budget_charges`, and
  `check ((arm is null) = (propensity_numerator is null))` and
  `check ((propensity_numerator is null) = (propensity_denominator is
  null))` on `enrollments`, are the `before insert or update` row triggers
  `scores_positive_denominator`, `evaluations_positive_denominator`,
  `evaluation_components_positive_denominator`,
  `error_budgets_positive_denominator`,
  `error_budget_charges_positive_denominator` and
  `enrollments_arm_propensity` (migration 0012), which raise
  `check_violation` (SQLSTATE 23514). The same rules are enforced by the
  database; the mechanism differs. The `enrollments_arm_propensity` trigger
  also requires a present `propensity_denominator` to be positive, which
  the specification does not state and which the exact rationals of the
  enrollment row need; and `require_positive` refuses `NaN` and
  `Infinity`, which the specification's `check (x_denominator > 0)` admits,
  since PostgreSQL orders both above every number, and neither is the
  denominator of a rational.
- Append-only and forward-once triggers: the specification states that rows
  are appended and never updated, except the study status, which moves
  forward once, and enforces it only by the runtime having no update path.
  The triggers `<table>_append_only` (`before update`, every table but
  `studies`) and `studies_forward_once` (`before insert or update` on
  `studies`: registered `active` without a terminal evaluation; identity,
  specification, digests and registration time never updated; the only
  move `active` to `terminal` with the terminal evaluation set) enforce it
  on every client (migration 0012), raising
  `integrity_constraint_violation` (23000) for a refused update and
  `check_violation` for a study registered other than active.
- Added checks `ordinal >= 0`, `position >= 0`, `prefix_length >= 0` and
  `component >= 0`: the Lean fields are `Nat`, and the specification's
  comments say "dense from 0".
- Constraint names: PostgreSQL's default names are spelled out
  (`studies_pkey`, `enrollments_study_id_unit_id_key`, ...) so that the
  README and the docstrings can name them.
- lean-pgx is pinned at `a6d8e63`, the commit before its generator started
  breaking array literals across lines inside structure instances, which
  the registered Lean release rejects for the multi-column keys of this
  schema; the reason is stated next to the pin in `MODULE.bazel`.
- The `specification` column: a `jsonb` object with named keys, rationals as
  `{"num": "<decimal>", "den": "<decimal>"}`, digests as 64 lowercase
  hexadecimal digits, naturals as JSON numbers, each closed set by its
  constructor name, a stake policy as `{"constantGrid": [...]}` or
  `{"predictable": {"name": ..., "digest": ...}}`, a selection as `"all"` or
  `{"ratio": ...}`, an allocation as `{"fixed": ...}` or `{"adaptive":
  ...}`, and `null` for an absent allocation or account, produced by
  `Savi.Store.Json.encodeStudySpec` and read by `decodeStudySpec`. The
  round trip `decodeStudySpec_encodeStudySpec` is proved at the
  `Lean.Json` tree level; the text level (`Lean.Json.compress`,
  `Lean.Json.parse`, and the key order and whitespace `jsonb` yields) is
  tested in `store_test` on every fixture specification and in the live
  test on the text read back from the column. The shipped queries read the
  keys `design`, `bound`, `alpha`, `minAdmitted`, `maxAdmitted`,
  `scoreDigest`, `selection`, `allocation`.
- Rationals in `numeric` columns: `Codec.ratToPair` builds PostgreSQL's
  base-10000 representation directly (`numericOfInt`, `numericOfNat`) and
  `Codec.ratOfPair` reads it back by the value formula (`intOfNumeric`),
  accepting the stripped forms PostgreSQL returns (trailing zero groups
  dropped, a display scale without a nonzero fractional group) and refusing
  a fractional or special value; `ratOfPair_ratToPair` is the round trip.
  Tickets, ordinals, positions and prefix lengths are `bigint` columns and
  components `integer` columns through `Int64` and `Int32`
  (`natOfInt64?_ofNat`, `natOfInt32?_ofNat`, `Ticket.ofInt64?_toInt64`).
- `Decision.vetoed`'s failing names are not stored: the `decision` column
  holds the specification's four labels. On load the names are rebuilt from
  the verdicts of the deciding row (`Decision.ofLabel`, `failingOf`): the
  row's own verdicts, or the terminal evaluation's for a `vetoed` row of a
  terminal study other than the terminal evaluation, which repeats its
  decision. The names of a loaded `vetoed` decision are therefore in
  condition order, the verdict order of the next entry.
- Verdict order: the `verdicts` table has no order column and the loader
  reads verdicts by `condition` under the collation `"C"`
  (`select_verdicts.sql`), the byte order of the names' UTF-8 encoding,
  which is the code-point order of Lean's `String` comparison; the
  PostgreSQL runtime orders the submitted verdicts in that order before the
  transition (`sortVerdicts`), so that the evaluation `evaluate` returns is
  the row a later load yields whatever the database's default collation,
  with the failing names of a `vetoed` decision in that order on both
  sides. The in-memory runtime keeps submission order, so on a study with
  several conditions whose verdicts are submitted out of name order
  `Evaluation.verdicts` and the order of the failing names differ between
  the two runtimes; the live test holds the PostgreSQL runtime under
  unsorted verdicts to the in-memory runtime under sorted ones, and the
  evaluation returned to the row `read` and `resume` yield.
- Row order of the loaded store: where the Runtime speaks of row order, the
  loader's `order by` clauses decide it: enrollments by `ordinal`,
  admissions by `position`, scores by `(unit_id, arm)`, exclusions by
  `unit_id`, evaluations by `(prefix_length, evaluated_at, id)`, components
  by `component`, verdicts by `condition`, the text columns `unit_id` and
  `condition` under the collation `"C"` so that the order does not depend
  on the database's default collation. Under the invariant the first two
  are the write orders, scores are at most one per unit and arm, and
  `latestEvaluation` is the row of greatest prefix length as before.
- The check queries: fifteen of the seventeen predicates are computed in
  SQL as the set of violating rows (a row per counterexample), the
  predicate holding exactly when the result is empty; two,
  `check_specification_digests_recorded.sql` and
  `check_evaluations_sound.sql`, return the rows the predicate reads,
  because they need SHA-256 of the canonical encoding and the exact fold,
  which are not restated in SQL: `checkSql` evaluates
  `specificationDigestsRecorded` on the study row and `evaluationsSound` on
  the rebuilt evaluation rows over the loaded enrollments, scores and
  admissions. The Phase 4 note that those two queries would rebuild the
  digest and the fold in SQL is superseded. `check_evaluations_absorbing.sql`
  compares decision labels and, for two `vetoed` rows of a study without a
  terminal evaluation, the names of their failing verdicts, because a
  loaded `vetoed` decision carries the failing names of its own verdicts
  there while every `vetoed` row of a terminal study carries the terminal
  evaluation's; on a loaded store the query therefore decides exactly the
  comparison of `Decision` values. `check_evaluations_decided.sql` compares
  decision labels alone, which on a loaded store is the comparison of
  `Decision` values, since a row it holds to the decision function carries
  the failing names of its own verdicts in verdict order, as the decision
  function computes them. That query and `check_scores_bounded.sql` decide
  `1 / alpha ≤ e` and `v = clip bound v` by cross-multiplication, which is
  the Lean predicate for a valid stored specification (`alpha` positive,
  `bound` nonnegative); the loader refuses a stored specification that
  fails `StudySpec.validate` as `corrupt` (`specificationOf`), which
  discharges the Phase 4 obligation `studiesValid` and makes the
  equivalence hold on every store the loader accepts.
  `check_valuation_fixed.sql` compares the hexadecimal text in lower case,
  as `Json.decodeDigest` accepts either case. The Lean predicates on the
  loaded store (`check`) are the definition, the queries (`checkSql`) the
  operator's shipped form, and the live test holds the two to each other on
  every store it builds, on stores corrupted by rows the runtime never
  writes, and on stores holding `vetoed` rows the runtime never writes,
  with and without a terminal evaluation.
- Timestamps: `registered_at` and `evaluated_at` are written by `now()` in
  the inserts and never read into Lean; the semantic order of rows is the
  ordinal, position or prefix length, as the specification says.
- Transactions and concurrency: one transaction per operation on one
  connection, with `select ... for update` on the study row (`lock_study`)
  and, for `register`, on the account's row (`lock_budget`) serializing
  the writers of a study or an account; `resume`, `read`, `check` and
  `checkSql` run in a `repeatable read read only` transaction, one
  snapshot. The layer issues `begin`, `commit` and `rollback` itself
  (`transaction`) rather than through pg-lean's `withTransaction`, whose
  action returns `Except Pg.Error`, because the failures of this layer
  after the first write (a typed decode or drift error, a `corrupt` row)
  are not `Pg.Error`s and must roll the transaction back; a failed
  `commit` is reported as `Error.transaction "commit"` with its outcome
  unknown, a failed `rollback` replaces the primary failure only when that
  was itself a transaction failure.
- `register` refuses `duplicateStudy` when a study row already has the
  drawn identity, checked with `lock_study` before the transition, which
  runs on the loaded account and no study.
- Additions the transitions and checks need: `select_account_charges.sql`
  (the sum of an account's charges), `select_budget.sql` and
  `select_budgets.sql` (the account of `register`; every account, which
  the two budget predicates read), `lock_study.sql`, `lock_budget.sql`,
  `insert_error_budget.sql` with `createBudget` (accounts exist before any
  operation and no operation creates them).
- `Runtime.evaluate` through the PostgreSQL runtime: `terminal_absorbing`
  semantics of Phase 4 are kept; the unique key
  `(study_id, prefix_length, runtime_digest)` is the database's form and
  the refusal `alreadyEvaluated` the runtime's stricter one, as recorded
  there; a second row at one prefix length under another build's digest is
  accepted by the database and refused by the runtime.
- The identities of the PostgreSQL runtime are drawn from the host's
  tickets as the in-memory runtime draws them, three per identity for
  `register`, `evaluate` and `resume` and one per `enroll`, so that both
  runtimes mint equal identities from equal tickets, which the live test
  relies on. Identities travel as `uuid` parameters without validation on
  the Lean side: text that is not a UUID fails through PostgreSQL as
  `Error.database` (SQLSTATE 22P02) where the in-memory runtime refuses
  `unknownStudy`, and the rows a study's identity finds are paired with the
  identity the study row carries (`loadStudy`), so that a request under
  another spelling of an existing identity loads a self-consistent store
  and is refused `unknownStudy`. `jsonb` refuses a NUL character inside a
  string, so a condition name or statement holding one registers in memory
  and fails through PostgreSQL as `Error.database`. `select_evaluations.sql`
  breaks a tie on `prefix_length`, possible only across library builds, by
  `evaluated_at`, so the later row `latestEvaluation` takes on a tie is the
  later-written one.
- `Savi.Store.Json` imports `Lean.Data.Json`, so the store, the facade and
  every consumer link the `Lean` package, which no earlier production layer
  does; the assurance test accepts it, and the Service layer reuses the
  encoders.
- The live test runs the same runner on PostgreSQL 18 (`live_test`) and 17
  (`live_test_17`); the compatibility test compares the generated contract
  across both.
- Statements of the library, not of the specification: the codec round
  trips `Decimal.nat?_natDigits`, `Decimal.int?_int`,
  `Decimal.parse?_string`, `Hex.value?_digit`, `Hex.decode_encode`,
  `Digest.ofByteArray?_bytes`, `Digest.ofHexString?_toHexString`,
  `Codec.natOfGroups_append`, `Codec.natOfGroups_groups`,
  `Codec.length_groups_pos`, `Codec.intOfNumeric_mk`,
  `Codec.intOfNumeric_numericOfNat`, `Codec.intOfNumeric_numericOfInt`,
  `Codec.ratOfPair_ratToPair`, `Codec.natOfInt64?_ofNat`,
  `Codec.natOfInt32?_ofNat`, `Ticket.ofInt64?_toInt64`, `Arm.ofDb_toDb`,
  `Arm.toDb_ofDb`, `Status.ofDb_toDb`, `Status.toDb_ofDb`,
  `Decision.ofLabel_toLabel`; the JSON round trips of `Savi.Store.Json`
  (`getObjVal?_mkObj`, `getObjVal?_mkObj_absent`, one `decode_encode`
  theorem per encoder, `decodeElems_map`, `encodeAllocation_ne_null`,
  `encodeAccountId_ne_null`, `keys_distinct`, `fields_keys`,
  `getObjVal?_encodeStudySpec`, `field_decodes`,
  `decodeStudySpec_encodeStudySpec`); and `terminalMarks_self` and
  `appended_self` on the rows a transition appends.

## Phase 6: service

The service layer is written over the Runtime and Store layers as the
request and response encoding `Savi.Service.Encoding`, the dispatch
`Savi.Service.Calls` and the binding `Savi.Service.Http` over the
toolchain's HTTP/1.1 server. Section 7 names the seven calls, states that
requests and responses carry exact rationals as decimal numerator and
denominator strings and digests as hexadecimal, and leaves the transport,
the shape of every other value and the answers to a malformed request
open. Each entry names what the layer decides beyond the literal section 7
and why.

- Transport: no pb64-lean transport dependency is added. The binding is an
  instance of `Std.Http.Server.Handler` served by the toolchain's
  `Std.Http.Server.serve` (module `Std.Http`, shipped with the registered
  Lean release), because the pb64-lean HTTP/1.1 library is not a public
  repository and cannot be pinned by commit and integrity as the module's
  dependencies are; the HTTP/2 library's server and client are scoped to
  Extended CONNECT tunnels, not request and response; the gRPC library
  needs the proto toolchain; and the toolchain's server is what a consumer
  of the library would use. The need the binding meets is a host process
  that owns outcomes and calls the runtime from another process. The
  binding is the separate target `//lean/Savi/Service:http` (root alias
  `//:service_http`), so a consumer of the encoding alone does not link the
  server; the facade imports the encoding and the dispatch only.
- Numbers, strings and the values the section leaves open: a rational is
  `{"num": "<decimal integer>", "den": "<decimal natural>"}`, the reduced
  form with a positive denominator, the store's codec of the
  `specification` column (section 7's "decimal numerator and denominator
  strings", two strings; the `Rat` of the toolchain is reduced, so the
  encoder emits the reduced pair); a natural number (ordinals, positions,
  prefix lengths, window bounds, grid exponents, tickets) is a JSON number
  without a fractional part or a sign, every such count lying below `2^53`,
  the range every JSON consumer carries exactly, while the unbounded
  numerator and denominator of a rational travel as strings; a digest is 64
  lowercase hexadecimal digits, either case accepted; an identity (`StudyId`,
  `UnitId`, `AccountId`, `EvaluationId`) is its text; a closed set
  (`Design`, `Arm`, `Status`, `ExclusionScope`, the constant decisions) is
  its constructor name, a constructor with fields a one-key object
  (`{"vetoed": [...]}`, `{"constantGrid": [...]}`, `{"ratio": ...}`); an
  optional value is `null` or the value; an object has named keys, which
  `Lean.Json.compress` renders in sorted order. The decoders accept
  uppercase hexadecimal, an unreduced pair (`{"num": "6", "den": "14"}`
  decodes to `3 / 7`), leading zeros and `-0` in a decimal string, a JSON
  number the parser normalizes to an integer (`1e3`), a duplicated key (the
  parser keeps the last value) and keys they do not read; they refuse a
  zero or negative denominator, a numerator or denominator that is not
  `-?[0-9]+` (`+3`, ` 3`, `1e3`, the empty string, `-`) or is a JSON number,
  a digest of another length or with a character outside `[0-9a-fA-F]`, a
  number with a fractional part (`2.0`) or a sign where a natural is
  expected, a ticket at or above `2^53`, an unknown constructor name, a
  missing field, a value of another kind, and text that is not JSON. The
  round trips are proved at the `Lean.Json` tree level and tested through
  the text level.
- `Register` refuses a `predictable` stake policy with the code
  `predictablePolicy` and the reason that the wire encoding cannot carry a
  stake rule, a function of the accepted prefix; a predictable policy is
  bound in-process at registration (the review decision on stake policies
  after phases 1 and 2). The dispatch decides on the stake policy alone,
  before the runtime validates the specification, so a predictable policy
  is refused as such even when the specification is otherwise invalid.
- `Score` carries `valueDigest`, the identity of the value function that
  produced the value, and the dispatch reads the study and refuses a digest
  other than the study's `scoreDigest` with the code `scoreDigestMismatch`
  before the runtime is called, section 7's "refuses a value digest other
  than the study's" at the wire boundary; the runtime's own check of the
  in-process host's valuation stays as recorded under Phase 4. The `Runtime`
  class carries no accessor for a study's digest, so the dispatch performs a
  `Read`; the study's digest never changes (`specification_immutable`), so
  the read and the score need no atomicity. The check precedes the runtime,
  so a foreign digest is refused before `notEnrolled`, `alreadyScored` or
  any other refusal of the unit.
- Routes: one route per call, `POST /register`, `/enroll`, `/score`,
  `/admit`, `/evaluate`, `/resume` and `/read`, the seven names in
  lowercase, every parameter in the JSON body, the reads included, so that
  every request has one shape (a body decoded by the call's `fromJson?`)
  and no study identity travels in a path segment, where it would need
  percent-decoding and a second decoder. The specification names the calls
  and leaves the transport open.
- Statuses: 200 with the untagged response object when the call returned;
  422 Unprocessable Content with an `Error` object for every refusal, the
  runtime's or the dispatch's, the code in the body telling them apart;
  400 Bad Request (`malformedRequest`) when the body is not JSON or is not
  the route's request; 404 Not Found (`unknownRoute`) when the path is none
  of the seven; 405 Method Not Allowed (`methodNotAllowed`) for a route
  requested with a method other than `POST`; 500 Internal Server Error
  (`failure`) when the host's run raised something that is not a refusal.
  A request the toolchain's server rejects before the handler (a malformed
  message, a body over its `maxBodySize`, an unsupported version) is
  answered by the server itself with an empty body and is the transport's,
  outside the service's contract.
- Responses: a scalar return is wrapped in a one-field object named after
  what it is (`{"study": ...}` for `Register`, `{"rule": ...}` for `Admit`,
  `{}` for `Score`), a structure return is sent as its object (`Enroll`,
  `Evaluate` and `Resume` return the enrollment or evaluation object);
  `Read` returns the `StudyView` object, section 7's "specification,
  enrollments, scores, admissions, exclusions, evaluations and verdicts",
  the verdicts and components nested in the evaluations as the Runtime's
  `StudyView` nests them.
- The tagged forms `Request` and `Response` (one-key objects keyed by the
  call's name, `{"admit": {...}}`, or by `refused`) exist for a transport
  that multiplexes calls on one channel; the HTTP binding sends and receives
  the untagged bodies, the route carrying the tag.
- `Application.call` runs in `IO`, and the host's `run` parameter of
  `Application.ofRuntime` is where the host's monad meets `IO` and where its
  refusals are translated to the wire `Error` (`Error.ofRuntime` maps a
  `Savi.Error` to its constructor name as the code); the two `Runtime`
  instances raise different types (`Savi.Error` in the in-memory runtime,
  `Savi.Store.Error` in the PostgreSQL runtime), so the transport-agnostic
  dispatch neither catches nor translates them. A failure that is not a
  refusal is answered 500. The toolchain serves connections concurrently,
  so `Application.call` may run concurrently; the PostgreSQL runtime
  serializes writers by its row locks, and the in-memory runner of the
  loopback test serializes through a reference.
- Verdict order on the wire is the array's order; the in-memory runtime
  keeps it and the PostgreSQL runtime sorts by name (Phase 5), so a
  `vetoed` decision's names may come back in name order from the latter.
- `admissible`, `parseAdmitted`, `Request.ofText?`, `Response.ofText?`,
  `Application.handle`: section 7 says nothing about the text a call may
  carry. The toolchain's parser recurses without a depth bound and expands
  a positive exponent into its digits, so a small request could cost the
  serving process its stack or memory. The binding and the text entry points
  therefore admit a text only after one pass over it (`admissible`): no
  bracket depth above `depthBound` (16, against the five levels of the
  deepest wire shape) and no fraction or exponent inside a number token,
  with string literals and their escapes tracked so that nothing inside a
  string counts. A refused text is answered 400 with `malformedRequest`.
  Every number the service reads is a natural written in digits, and the
  encoders render naturals as digits, so every text the encoders produce is
  admitted; that acceptance is established by the tests on every request
  and response value the test suite encodes, not by a theorem, because the
  toolchain states no lemma about the shape of `Lean.Json.compress`.
- `Application.handle` answers a method other than `POST` with 405 and an
  `Allow: POST` header, as a 405 requires.

## Open items

Advisory findings of the reviews that were not acted on, recorded here so
that they are not lost. None affects a proved statement.

- Service: the 500 answer carries the text of whatever the host's run
  raised; a host serving publicly may prefer a fixed message.
- Service: the tagged forms `Request` and `Response` (`request_roundtrip`,
  `response_roundtrip`, the text forms) have no consumer in the repository;
  the binding sends and receives untagged bodies. They stay for a transport
  that multiplexes calls.
- Service: `Register` refuses every `predictable` policy, including one
  whose digest the serving process's host does carry; the in-process host's
  valuation digest and exclusion rules still bind wire calls, as recorded
  under Phase 4, so the wire and the library differ only in that the wire
  cannot name a stake rule.
- Service: `decodeNat` accepts `-0` and naturals of any magnitude; the
  service emits naturals below 2^53 and states no input bound.
- Service: a multi-key tagged object decodes by the first matching key in
  call order; an optional value is sent as `null`, never omitted.
- Service: only the scored design crosses the dispatch and the wire end to
  end in the tests; the other designs are covered by the codec round trips
  and by the runtime and store tests.
- Service: `loopback_test` needs loopback TCP inside the sandbox; a runner
  that forbids sandbox networking would need it tagged `requires-network`.
- Tests: the scripted ticket source and the run abbreviation are restated
  in three test modules.
- Review coverage: each layer was reviewed adversarially from three
  perspectives and its blocking findings fixed. The confirming rounds that
  never ran are the third Runtime round, the second Theory round after its
  fixes, and the second Service round after the text admission; the fixes
  of those rounds were verified by the checks and by one further reading,
  not by another review.

