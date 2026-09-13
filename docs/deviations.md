# Deviations from the specification

Every statement of the specification that could not be stated or proved as
written is kept under its name in the nearest provable form. This file records
each such change and its reason. Entries are grouped by phase and name the
declaration they concern.

Version 1.1 of the specification (`docs/spec.tex`) is revised against the
library: every signature in it is the implementation's, and its revision
notes list the corrections that building the library found. An entry that
version 1.1 states as written is reduced to a line saying so and naming the
section; an entry that remains a difference stays as it was. Section numbers
are those of version 1.1.

## Phase 0: scaffold

No statement of the specification is involved in this phase.

## Phase 1: core

Specification 1.1 writes the binders `stake` and `stakes`, as the library
does; version 1.0 wrote `λ` and `λs`, a reserved token in Lean 4.

- `ipwScore`: resolved in specification 1.1, section 4, which defines it
  as the library does.
- `efactor` (explicit parameters): resolved in specification 1.1, section
  4, which states `efactor (bound margin stake : Rat)`.
- `efactor` (assigned design): resolved in specification 1.1, section 4 and
  revision note 1: the bet is against the range of the weighted score,
  `bound / min p (1 - p)`, and `betFactor_ipwScore_counterexample` is named
  there; the reading of `CounterfactualNull` this entry once recorded is
  section 5's definition.
- `componentWealth`: resolved in specification 1.1, section 4.
- `evidence`: resolved in specification 1.1, section 4.
- `decide`: resolved in specification 1.1, section 4, which states the
  explicit parameters and the order of tests the library follows; its
  concept of a decision (section 2) has rejection at or after the minimum
  admitted count, as `decide` decides.
- `betFactor_nonneg`: resolved in specification 1.1, section 4.
- `componentWealth_append`: resolved in specification 1.1, section 4.
- `evidence_append`: resolved in specification 1.1, section 4.
- `rejectNull_implies_verdicts`: resolved in specification 1.1, section 4.
- `rejectNull_implies_window`: resolved in specification 1.1, section 4.
- `decide_exhausted_iff`: resolved in specification 1.1, section 4.
- `clip_abs_le`: the magnitude is written `(clip bound x).abs`, the core
  toolchain's `Rat.abs`, because the `|·|` notation belongs to Mathlib, which
  Core does not import.
- `componentWealthWith`: resolved in specification 1.1, section 4 and
  revision note 2, which declare it as the library's.
- `evidenceWith`: resolved in specification 1.1, section 4 and revision
  note 2, which declare it as the library's.
- `componentWealthWith_nil`, `componentWealthWith_append`,
  `componentWealthWith_const`, `evidenceWith_nil`, `evidenceWith_append`:
  statements of the library, not of the specification.
  `componentWealthWith_append` and `evidenceWith_append` are the
  specification's `componentWealth_append` and `evidence_append` with the
  stake of the admitted unit being each rule applied to `pre`, the accepted
  prefix before it. `evidenceWith_const` is resolved in specification 1.1,
  section 4, which states it.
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
- `StakePolicy.components`: resolved in specification 1.1, section 3.1 and
  revision notes 2 and 10: a constant grid has one component `2^(-e)` per
  exponent and a predictable policy evaluates through its rules;
  `components` is `[]` for a predictable policy, whose evidence is never
  read from it.
- `StakePolicy.rules`: the specification defines no such function. The
  library's `rules` maps each component of a constant grid to the constant
  function of the accepted prefix returning it, so that a constant grid
  evaluates through `evidenceWith` (`StudySpec.evidenceWith_const`), and is
  `[]` for a predictable policy, as `components` is, its rules being the
  host's `StakeRule`.
- `StakeRule`: resolved in specification 1.1, section 3.2, which states it
  and its binding at registration.
- `StudySpec.efactor`, `StudySpec.componentWealth`, `StudySpec.evidence`,
  `StudySpec.decide`: resolved in specification 1.1, section 4, which states
  the explicit forms and, in section 5, applies `s.evidence` and `s.decide`.
- `StudySpec.componentWealthWith`: the specification has no such
  declaration; Core's `componentWealthWith` (Phase 1) under the `StudySpec`
  namespace, applied to `s.bound` and `s.margin`.
- `StudySpec.evidenceWith`: the specification has no such declaration;
  Core's `evidenceWith` (Phase 1) under the `StudySpec` namespace, applied
  to `s.bound` and `s.margin`. A constant grid is evaluated by it through
  `StakePolicy.rules` and a predictable policy through the components of the
  host's `StakeRule`.
- `StudySpec.componentWealth_append`, `StudySpec.evidence_append`,
  `StudySpec.rejectNull_implies_verdicts`,
  `StudySpec.rejectNull_implies_window`, `StudySpec.decide_exhausted_iff`:
  resolved in specification 1.1, section 4, which states the theorems over
  explicit parameters; these are their forms over a `StudySpec`.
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
- `StudySpec.Valid`: resolved in specification 1.1, section 3.1 and
  revision note 10, which state all ten conjuncts.
- `StudySpec.Valid.fixed`: resolved in specification 1.1, section 3.1; the
  grid it stands on is recorded under `propensity`.
- `StudySpec.Valid.selection`: resolved in specification 1.1, section 3.1.
- `StudySpec.Valid.stakes`: resolved in specification 1.1, section 3.1.
- `StudySpec.Valid.assignedSelection`: resolved in specification 1.1,
  section 3.1.
- `StudySpec.validate`: resolved in specification 1.1, section 3.1, which
  names the decidable checker through `validate_ok_iff_valid`; its
  `Except String Unit` form and the order of its messages are the
  library's, and `StudySpec.decidableValid` decides `s.Valid` by running it.
- `ExclusionScope.baselineOutcome`: resolved in specification 1.1, section
  3.1.
- `Valuation.excludeByBaseline`: resolved in specification 1.1, section 3.2
  and revision note 10, which state that it reads the stored clipped score.
- `selection_deterministic`: resolved in specification 1.1, section 4; the
  stored-selection invariant it leaves to the runtime is
  `Store.Invariant.selectionRecorded` (Phase 4).
- `armOf`: the specification applies `armOf p t` in `AssignmentExogenous`
  and `arms_from_tickets` without defining it. The library defines it as
  `candidate` exactly when the ticket is below `p · 2^53`, the convention
  the specification states for `Selection.ratio`.
- `armOf_ticket_bound`: resolved in specification 1.1, section 4; the
  companions `armOf_candidate_iff`, `armOf_baseline_iff`, `armOf_of_nonpos`,
  `armOf_of_one_le` and `armOf_candidate_count` are statements of the
  library.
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
- `allocation_within_floor`: resolved in specification 1.1, section 4,
  which takes `s.Valid`; `allocation_within_floor_of_le_half` is a statement
  of the library.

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

Specification 1.1 writes `stake`, `prefixOf` and `prefixInputs`, as the
library does; version 1.0 wrote `λ` and `prefix`, reserved tokens in Lean 4.
Processes are real-valued: the core functions on
exact rationals enter the statements through the cast to the reals. The
named theorems live in `namespace Savi`; the helper lemmas of the layer live
in `Savi.Theory`, are statements of the library and not of the
specification, and are recorded here only where they carry a definition the
named theorems depend on. Every hypothesis on a conditional expectation or on
a distribution is a modeling assumption that stored data cannot check; the
docstrings name them as such.

- `EFactorNull`: resolved in specification 1.1, section 5 and revision note
  5, which state the structure with its four fields and the reason;
  `EFactorNull.integrable` is a statement of the library.
- `ScoreNull`: resolved in specification 1.1, section 5 and revision note 5.
- `CounterfactualNull`: resolved in specification 1.1, section 5 and
  revision note 6, which state it over both arms' scores.
- `AssignmentExogenous`: resolved in specification 1.1, section 5 and
  revision note 3, which state the conditional-probability form over
  `pastAndScores` and `candidateIndicator`. The incompatibility of the 1.0
  form with it under a positive floor is
  `Theory.assignmentExogenous_not_predictable` and
  `Theory.assignmentExogenous_not_of_ticket_predictable`: on the library's
  filtration the past `F n` carries nothing of the ticket of unit `n + 1`.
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
- `crossingIndex`: resolved in specification 1.1, section 5 and revision
  note 7, which define the truncated index.
- `growthRate`: resolved in specification 1.1, section 5, which states its
  form; `Theory.growthRate_le_condExp_log` and
  `Theory.log_one_add_ge_sub_sq` are statements of the library.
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
- `betFactor_efactorNull`: resolved in specification 1.1, section 5.
- `product_supermartingale`: resolved in specification 1.1, section 5.
- `mixture_supermartingale`: resolved in specification 1.1, section 5,
  which drops `hne`; `Theory.mean_supermartingale` is a statement of the
  library.
- `ville`: resolved in specification 1.1, section 5;
  `Theory.measure_crossing_within_le` is a statement of the library.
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
- `anytime_typeI_le`: resolved in specification 1.1, section 5, which
  states it over an input process with the per-component null and names
  the design and stake-rule variants recorded below; the set counts
  rejection at every prefix length at or above `minAdmitted`, as `decide`
  does, and fixedness of the valuation is the shipped check
  `valuationFixed` named in section 7.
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
- `ipw_efactorNull`: resolved in specification 1.1, section 5 and revision
  notes 1, 3 and 6, which state `hs`, `hdesign`, `hf`, `hfloor`, `hΛ` and
  the conclusion over `assignedEfactorSeq`; on stored rows `hfloor` is
  discharged by `propensitiesOnGrid` (Phase 4), and the proof is the tower
  argument through `pastAndScores`
  (`Theory.condExp_ipwScore_observedScore`).
- `crossingIndex_expectation_le`: resolved in specification 1.1, section 5
  and revision note 7, which state the component stake, `hhalf`, `hgrowth`,
  `hs`, `hdesign` and `hD`; the proof is optional stopping of the log-wealth
  submartingale (`Theory.logWealth_sub_growth_submartingale`,
  `Theory.crossingIndex_le_hittingBtwn`).
- `notCrossed_by_max_le`: resolved in specification 1.1, section 5 and
  revision note 7, which state `hmax`, `[StandardBorelSpace Ω]` and the
  component stake; without a lower bound on `maxAdmitted` the
  constant-exponent form is false, and the proof is the Azuma–Hoeffding
  inequality on the centered log increments
  (`Theory.hasCondSubgaussianMGF_sub_of_mem_Icc`,
  `Theory.measureReal_sum_sub_ge_le`).
- `expected_falseRejections_le`: resolved in specification 1.1, section 5
  and revision note 9, which state the domination form. The dominating
  function is `Theory.falseCrossingCount`; the lower-integral and Bochner
  forms are `Theory.lintegral_falseRejectionCount_le` and
  `Theory.integral_falseRejectionCount_le`, the latter under measurability
  of the events that the submitted verdicts hold.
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
- `UniformTickets`: resolved in specification 1.1, section 5 and revision
  note 3, which state the structure; stored data cannot check it.
- `AssignmentExogenous_of_uniformTickets`: resolved in specification 1.1,
  section 5 and revision note 4, which state it with `hc`, `hb` and
  `hgrid`; on stored rows `hgrid` is `propensities_on_grid` and `hA` is
  `arms_from_tickets` (Phase 4), and the proof evaluates the conditional
  expectation by independence (`Theory.condExp_indicator_of_indep`,
  `Theory.condExp_candidateIndicator_eq`).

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
  `specification_digest` (section 6) and defines no function producing it.
  The library defines it as SHA-256 of `Canonical.studySpec s`, the encoding
  of the thirteen fields of the specification in declaration order.
- `acceptedPrefix`: the specification applies `acceptedPrefix adm` without
  defining it. The library defines it as the admissions ordered by position,
  by stable insertion (`insertByPosition`), so that the accepted prefix is
  read from the admission rows in any row order.
- `acceptedPrefix_append`: resolved in specification 1.1, section 7, which
  states the hypothesis `h`; `mem_acceptedPrefix`, `length_acceptedPrefix`,
  `mem_insertByPosition`, `length_insertByPosition` and
  `insertByPosition_eq_append` are statements of the library.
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
- `evaluate_cache_eq`: resolved in specification 1.1, section 7 and
  revision note 8, which state the conjunction under `hl`, `hd` and `hn`;
  `evaluateWith_eq_foldFrom` and `evaluateWith_eq_of_sound` are the
  cached-path forms the runtime uses, and `prefixWealth_eq_evaluate`
  derives the soundness hypothesis from the invariant on the executable
  path.
- `resume_eq`: resolved in specification 1.1, section 7 and revision note
  8; `continueFrom_eq_foldFrom` is the cached-path form and
  `resume_components_eq` the executable-path statement under the
  invariant.
- `evaluation_binds_spec`: resolved in specification 1.1, section 7, which
  states it under `st.Invariant` and names
  `check_specification_digests_recorded`; `evaluation_binds_spec_of_check`,
  `specificationDigestsRecorded_of_invariant`, `specification_immutable`
  and `terminal_set_once` are statements of the library.
- `arms_from_tickets`: resolved in specification 1.1, section 7, which
  states it over the shipped check; `armsFromTickets_of_invariant` is a
  statement of the library.
- `propensities_on_grid`: resolved in specification 1.1, section 7 and
  revision note 4; `propensitiesOnGrid_of_invariant` is a statement of the
  library.
- `admit_excludes_disjoint`: resolved in specification 1.1, section 7,
  which states it under `st.Invariant` and names
  `check_admitted_not_excluded`; `admit_excludes_disjoint_of_check` and
  `admittedNotExcluded_of_invariant` are statements of the library.
- `terminal_absorbing`: resolved in specification 1.1, section 7, which
  states it under `st.Invariant` and names `check_evaluations_absorbing`;
  `terminal_absorbing_of_check` and `evaluationsAbsorbing_of_invariant` are
  statements of the library.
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
  persistence layer. Section 8 gates none of those calls on status,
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
  not taken: the first gates a call section 8 does not gate and leaves
  `terminal_absorbing` with nothing to state, and the second stores
  verdicts other than the ones the host submitted, which section 3 says
  are stored verbatim. The verdicts row of section 7 (rejecting the null
  requires every registered condition to hold) therefore binds the rows
  `Store.Invariant.evaluationsDecided` names, and the shipped check
  `evaluationsDecided` (`sql/queries/check_evaluations_decided.sql`) holds
  a persisted store to exactly those rows, excluding the rows of a terminal
  study other than its terminal evaluation, which repeat its decision.
  `evaluationsDecided_of_invariant` shows a store the operations built
  passes it.
- `enroll`, `admit` (exclusion rules by scope): section 8 has `Admit` apply
  the registered exclusion rules by scope and append the exclusion row, and
  `Enroll` write the enrollment row only. The library applies the
  enrollment-scope rule in `enroll`, from the enrollment data, and appends
  its exclusion row there, because `EnrollmentData` is not persisted (the
  schema of section 6 has no column for it) and `admit` takes no data
  (section 3's `Runtime.admit`). `admit` reports such an exclusion without
  change and applies only the baseline-scope rule before appending an
  admission or an exclusion. The two repeats of `admit` differ: for an
  excluded unit it appends nothing and reports the stored rule again, the
  reading of section 3's "else the rule" on stored data, while for an
  admitted unit it refuses with `alreadyAdmitted`, because reporting `none`
  again would be indistinguishable from a second admission, which the
  unique key `(study_id, unit_id)` of `admissions` (section 6) refuses. An exclusion naming a rule not registered with
  the scope it was applied in is refused (`Error.unregisteredRule`), by
  `enroll` for the enrollment scope and by `admit` for the baseline scope.
  `admit` applies the baseline-scope rule only after the unit's rows yield
  its input (`inputOf`), so under `paired` a unit is excluded by its
  baseline outcome only once its candidate outcome is also scored; section 8
  applies the rules by scope and then appends, and implies completeness
  only for an admission. The order keeps one precondition for both rows
  `admit` appends, so that an exclusion, like an admission, is written only
  for a unit whose scoring is finished and `scoresIncomplete` tells the host
  to finish it first; the scope is enforced by the type of
  `Valuation.excludeByBaseline` either way.
- `register`, `enroll`, `score`, `admit`, `evaluate` (refusals section 8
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
  (`budgetExceeded`), which no constraint of the schema (section 6) implies,
  the `error_budgets.bound` column having no check against the sum of the
  account's charges, and which `Store.Invariant.chargesBounded` and the
  bound on the expected number of false rejections across the account
  (section 2, `expected_falseRejections_le`) need; `score` and `admit` refuse
  a unit that is not selected (`notSelected`), since only selected units are
  scored and admitted; `evaluate` refuses a verdict list that does not name
  every registered condition exactly once (`verdictsMismatch`), where the
  specification's `decide` accepts any list. Each strengthens section 8 and
  the service layer mirrors it. The remaining refusals mirror a constraint
  of the schema (section 6) or a row of the table of section 7:
  `duplicateStudy` the primary key of `studies`; `unknownStudy` the foreign
  key from every other table to `studies`; `unknownAccount` the foreign key
  from `error_budget_charges` to `error_budgets`; `duplicateUnit` the unique
  key `(study_id, unit_id)` of `enrollments`; `notEnrolled` the foreign key
  from `scores`, `admissions` and `exclusions` to `enrollments`, the
  exogeneity row of section 7 ("a score row cannot exist without its
  enrollment row"); `armRequired` and `armNotAllowed` the `scores.arm`
  column, "null except `paired`"; `alreadyScored` the unique key
  `(study_id, unit_id, arm)` of `scores`; `alreadyAdmitted` the unique key
  `(study_id, unit_id)` of `admissions`; `scoresIncomplete` the admissions
  row of section 7 ("every admitted unit is enrolled and scored");
  `duplicateEvaluation` the primary key of `evaluations`; and
  `alreadyEvaluated` the unique key of `evaluations`, stricter than it as
  recorded under `terminal_absorbing` semantics.
- `Runtime.read : StudyId → m StudyView`: resolved in specification 1.1,
  section 3.3, which states it and `StudyView`.
- `Runtime.resume`: resolved in specification 1.1, sections 3.3 and 8: the
  stored evaluation of the current prefix, or a rebuild by replay that
  carries no fresh decision, the terminal decision when the study is
  terminal and `continue` otherwise. The rebuilt evaluation is not stored,
  and the library consults the latest stored evaluation alone, which under
  the invariant matches the prefix it claims
  (`Store.Invariant.evaluationsPrefix`); `resume_components_eq` states the
  components for a constant grid.
- `Evaluation`: resolved in specification 1.1, section 3.3, which states
  `id` and `runtimeDigest`; the accessor forms `Store.scores st id unit` and
  `Store.scoreDigest : Option Digest` are the library's.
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
  then clips once more through `betFactor`; specification 1.0's
  `pairedScore` was the difference of the two raw values, clipped once, and
  1.1 states the paired input as the clipped score, candidate minus
  baseline, with no raw-value form. The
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
  verdicts row of section 7 binds, as recorded under `terminal_absorbing`
  semantics; `scoresBounded` is the checkable form of
  `Store.Invariant.scoresBounded`, the scores row of section 7 ("e-factors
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
- `StakePolicy.predictable`: resolved in specification 1.1, sections 2 and
  3.1, which state that the rules are supplied in-process at registration.
  The refusals `stakeRuleMismatch` of `register`, `enroll`, `evaluate` and
  `resume`, and the refusal of a rule without a component (as of a grid
  without an exponent), are the library's; the modeling assumption on the
  host's rule is at the head of this section.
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
  3 marks `Enrollment.arm` "comparative designs only" and section 8 has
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
  enrollments row of section 7 reach stored rows), `propensitiesOnGrid`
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
  exogeneity of section 7 rests on is stated as theorems rather than read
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

The persistence layer is written over the exact schema of section 6 and the
names of the Runtime layer. Its modules are `Savi.Store.Basic`, `Decimal`,
`Hex`, `Codec`, `Json`, `Load`, `Write`, `Postgres` and `Check`, over the
migrations under `sql/migrations` and the queries under `sql/queries`, from
which the Bazel rule `lean_pg_library` of lean-pgx generates the checked
library `SaviDb`. Each entry names what differs from the literal section 6
or section 8 and why.

- Schema qualification: resolved in specification 1.1, section 6, which
  places the tables under the schema `savi`.
- Enumerated types: resolved in specification 1.1, section 6, which admits
  enumerated types for the closed-set checks. The types are
  `savi.study_status`, `savi.arm` and `savi.decision` with the
  specification's labels (migration 0001), derived as
  `SaviDb.Types.SaviStudyStatus`, `SaviArm` and `SaviDecision` and converted
  by `Status.toDb`/`ofDb`, `Arm.toDb`/`ofDb` and
  `Decision.toLabel`/`ofLabel` with their round trips.
- Triggers in place of checks: resolved in specification 1.1, section 6,
  which admits row triggers for the numeric checks; the triggers are named
  in migration 0012 and raise `check_violation` (SQLSTATE 23514). Beyond
  the specification, `enrollments_arm_propensity` requires a present
  `propensity_denominator` to be positive, and `require_positive` refuses
  `NaN` and `Infinity`, neither the denominator of a rational.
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
- Transactions and concurrency: `Conn` owns a checked connection and one
  asynchronous ownership permit. `attach` takes an idle raw connection once;
  the host then uses only the managed connection and closes it with
  `Conn.close`. Copies of `Conn` or `Env` share the permit. `transaction`
  acquires it before `begin` and releases it after `commit` or `rollback`,
  including when the action returns a refusal or raises an exception.
  Waiters suspend without blocking a worker thread. There is one transaction
  per operation, with `select ... for update` on the study row (`lock_study`)
  and, for `register`, on the account's row (`lock_budget`) serializing
  the writers of a study or an account across different connections;
  `resume`, `read`, `check` and
  `checkSql` run in a `repeatable read read only` transaction, one
  snapshot. The layer issues `begin`, `commit` and `rollback` itself
  (`transaction`) rather than through pg-lean's `withTransaction`, whose
  action returns `Except Pg.Error`, because the failures of this layer
  after the first write (a typed decode or drift error, a `corrupt` row)
  are not `Pg.Error`s and must roll the transaction back; a failed
  `commit` is reported as `Error.transaction "commit"` with its outcome
  unknown, a failed `rollback` replaces the primary failure only when that
  was itself a transaction failure.
- `Session` is the generated checked connection exposed within a
  `Conn.withSession` or `transaction` callback. The low-level loaders,
  writer and generated query runners take that session; it must not escape
  the callback, which must not reacquire the same connection. Runtime
  operations, `check`, `checkSql` and `createBudget` acquire ownership
  themselves. This replaces the unowned `Conn` alias and raw-connection
  transaction signature so overlapping calls cannot share a transaction.
- `check_evaluations_decided.sql` reads `minAdmitted` and `maxAdmitted` as
  `numeric`. The specification's limits are naturals stored in JSON, not
  `bigint` columns, and valid limits above the `bigint` range must compare
  against a stored prefix length without narrowing. The live tests check
  agreement with the Lean report for such limits.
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
toolchain's HTTP/1.1 server. Section 8 names the seven calls, states that
requests and responses carry exact rationals as decimal numerator and
denominator strings and digests as hexadecimal, and leaves the transport,
the shape of every other value and the answers to a malformed request
open. Each entry names what the layer decides beyond the literal section 8
and why.

- Transport: resolved in specification 1.1, section 8, which leaves the
  transport to the consumer and names the shipped binding over the
  toolchain's HTTP/1.1 server as a separate target (`//lean/Savi/Service:http`,
  alias `//:service_http`). The pb64-lean HTTP/1.1 library is not a public
  repository, which is why no transport dependency is pinned.
- Numbers, strings and the values the section leaves open: a rational is
  `{"num": "<decimal integer>", "den": "<decimal natural>"}`, the reduced
  form with a positive denominator, the store's codec of the
  `specification` column (section 8's "decimal numerator and denominator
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
- `Register` refuses a `predictable` stake policy: resolved in specification
  1.1, section 8 and revision note 2. The dispatch decides on the stake
  policy alone, before the runtime validates the specification, and answers
  with the code `predictablePolicy`.
- `Register` admits a constant grid only when every exponent is at most
  `maxStakeGridExponent` (1024) and the sum of `e + 1` is at most
  `maxStakeGridCost` (4096), checked by `stakeGridAdmissible` before calling
  the runtime. An exponent `e` describes a denominator `2^e` with `e + 1`
  bits; the aggregate also bounds the component count when exponents are
  zero. The check uses comparisons and subtraction, stops at the first
  excess, and never exponentiates. A refused grid returns `stakeGridTooLarge`
  with HTTP 422. Section 8 states no resource limits; these fixed bounds
  supplement its text admission. `StudySpec.Valid`, the
  in-process runtime and the generic codecs retain their unrestricted
  natural exponents and unconditional round-trip statements.
- `Score` carries `valueDigest`, the identity of the value function that
  produced the value, and the dispatch reads the study and refuses a digest
  other than the study's `scoreDigest` with the code `scoreDigestMismatch`
  before the runtime is called, section 8's "refuses a value digest other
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
  `Read` returns the `StudyView` object, section 8's "specification,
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
  so `Application.call` may run concurrently; the PostgreSQL runtime holds
  connection ownership throughout each transaction and uses row locks
  across different connections, and the in-memory runner of the
  loopback test serializes through a reference.
- Verdict order on the wire is the array's order; the in-memory runtime
  keeps it and the PostgreSQL runtime sorts by name (Phase 5), so a
  `vetoed` decision's names may come back in name order from the latter.
- `admissible`, `parseAdmitted`, `Request.ofText?`, `Response.ofText?`,
  `Application.handle`: section 8 says nothing about the text a call may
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
  under Phase 4. The wire also bounds constant-grid resource costs as
  recorded under Phase 6.
- Service: the generic `decodeNat` accepts `-0` and naturals of any
  magnitude. Registration imposes the Phase 6 constant-grid bounds before
  evaluation; other natural fields keep their stated type bounds.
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
