import Savi.Core.Bet
import Savi.Spec.Study
import Savi.Spec.Evaluate
import Savi.Spec.Host
import Savi.Spec.Assign
import Savi.Runtime.Store
import Savi.Runtime.Digest
import Savi.Runtime.Evaluate

/-!
# The operations

The host record the runtime is built over, the errors the operations refuse
with, and the seven operations as transitions on the store: `register`,
`enroll`, `score`, `admit` and `evaluate` append rows, `resume` and `read`
change nothing. Each transition checks its conditions in a fixed order and
refuses with the first failure.
-/

namespace Savi

/-- What the host supplies in-process: its valuation of outcomes and, for a
predictable stake policy, the stake rule bound to the study at
registration. -/
structure Host (Outcome : Type) where
  /-- The host's valuation of outcomes. -/
  valuation : Valuation Outcome
  /-- The host's stake rule, if it supplies one. -/
  stakeRule : Option StakeRule

/-- Resolves a constant grid to its constant rules. For a predictable policy,
each rule projects the rational value of its host component's `Stake` on the
given prefix. Resolution succeeds when the host supplies a nonempty list of
components with the registered digest. -/
def Host.rules? {Outcome : Type} (host : Host Outcome) (s : StudySpec) :
    Option (List (List Input → Rat)) :=
  match s.stakes with
  | .constantGrid _ => some s.stakes.rules
  | .predictable _ d =>
    match host.stakeRule with
    | some r =>
      if !r.components.isEmpty && r.digest == d then
        some (r.components.map fun f pre => (f pre).value)
      else none
    | none => none

/-- Every rule resolved by the host returns a stake in `[0, 1]` on every prefix. -/
theorem Host.rules?_mem_bounds {Outcome : Type} {host : Host Outcome} {s : StudySpec}
    {rules : List (List Input → Rat)} (h : host.rules? s = some rules) :
    ∀ r ∈ rules, ∀ pre, 0 ≤ r pre ∧ r pre ≤ 1 := by
  intro r hr pre
  unfold Host.rules? at h
  split at h
  · cases h
    obtain ⟨stake, hstake, rfl⟩ := List.mem_map.mp hr
    have hb := StakePolicy.mem_components hstake
    exact ⟨Rat.le_of_lt hb.1, hb.2⟩
  · split at h
    · split at h
      · cases h
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
        exact ⟨(f pre).nonneg, (f pre).le_one⟩
      · contradiction
    · contradiction

/-- With the rules resolved by the host, the specialized wealth computation agrees
with cached continuation or full replay under those rules. -/
theorem Host.wealthFrom_eq {Outcome : Type} {host : Host Outcome} {s : StudySpec}
    {rules : List (List Input → Rat)} (h : host.rules? s = some rules)
    (latest : Option Evaluation) (pre : List Input) :
    s.wealthFrom rules latest pre = match latest with
      | some l => evaluateWith l.cache s rules pre
      | none => s.evaluate rules pre := by
  cases hs : s.stakes with
  | predictable => cases latest <;> simp only [StudySpec.wealthFrom, hs]
  | constantGrid exponents =>
    have hr : rules = s.stakes.rules := by simpa [Host.rules?, hs] using h.symm
    subst rules
    cases latest with
    | none => simp only [StudySpec.wealthFrom, hs, StudySpec.evaluateGrid]
    | some l =>
      simp only [StudySpec.wealthFrom, hs, evaluateWith, StakePolicy.rules, List.length_map]
      rw [← hs]
      rfl

/-- The refusals of the operations. -/
inductive Error
  /-- The specification fails `StudySpec.validate` for the given reason. -/
  | invalidSpecification (reason : String)
  /-- The host's valuation is not the one the study names. -/
  | scoreDigestMismatch
  /-- The study's predictable stake policy names no stake rule the host
  supplies, or the rule it names has no component. -/
  | stakeRuleMismatch
  /-- A study with this identity is registered. -/
  | duplicateStudy
  /-- No study with this identity is registered. -/
  | unknownStudy
  /-- The named error budget account does not exist. -/
  | unknownAccount
  /-- The charge would take the account's charges over its bound. -/
  | budgetExceeded
  /-- The unit is enrolled in the study. -/
  | duplicateUnit
  /-- The unit is not enrolled in the study. -/
  | notEnrolled
  /-- The unit is not selected for scoring. -/
  | notSelected
  /-- The host's exclusion names a rule not registered with the scope it was
  applied in. -/
  | unregisteredRule (rule : String)
  /-- The `paired` design needs the arm of the outcome. -/
  | armRequired
  /-- Only the `paired` design takes an arm with a score. -/
  | armNotAllowed
  /-- The unit has a score for this arm. -/
  | alreadyScored
  /-- The `direct` design takes a nonnegative e-factor. -/
  | negativeEFactor
  /-- The unit is admitted. -/
  | alreadyAdmitted
  /-- The unit's scores are incomplete for the design. -/
  | scoresIncomplete
  /-- The verdicts do not name exactly the registered conditions. -/
  | verdictsMismatch
  /-- An evaluation of the current accepted prefix is stored. -/
  | alreadyEvaluated
  /-- An evaluation with this identity is stored. -/
  | duplicateEvaluation
deriving DecidableEq, Repr

/-- The accepted prefix of a study with its component wealths under the
rules, continued from the latest stored evaluation through `evaluateWith`
and rebuilt when it does not match. `Host.wealthFrom_eq` identifies its
components with those used at evaluation and adaptive enrollment. -/
def prefixWealth (st : Store) (s : Study) (rules : List (List Input → Rat)) :
    List Input × List Rat :=
  let pre := inputs st s
  (pre, match st.latestEvaluation s.id with
    | some l => evaluateWith l.cache s.specification rules pre
    | none => s.specification.evaluate rules pre)

/-- The study row registered for a specification: active, with the digest
of the specification and the identity of the host's value function. -/
def Study.registered (id : StudyId) (spec : StudySpec) : Study :=
  ⟨id, spec, Savi.specificationDigest spec, spec.scoreDigest, .active, none⟩

/-- Whether the verdicts name exactly the registered conditions, each
once. -/
def verdictsMatch (conditions : List Condition) (verdicts : List Verdict) : Bool :=
  let names := verdicts.map Verdict.name
  Decidable.decide names.Nodup && conditions.all (fun c => names.contains c.name) &&
    verdicts.all fun v => (conditions.map Condition.name).contains v.name

namespace Store

variable {Outcome : Type}

/-- The store with one study made terminal by an evaluation: the one update
path of a study row. -/
def markTerminal (st : Store) (id : StudyId) (evalId : EvaluationId) : Store :=
  { st with studies := st.studies.map fun s =>
      if s.id = id then { s with status := .terminal, terminalEvaluation := some evalId } else s }

/-- Registers a study: the specification must be valid, name the host's
valuation by its digest and, for a predictable stake policy, the host's stake
rule by its digest; the identity must be new; when the specification names an
error budget account, the account must exist and its charges with this
study's `alpha` must stay within its bound, and the charge is appended. -/
def register (host : Host Outcome) (id : StudyId) (spec : StudySpec) (st : Store) :
    Except Error Store :=
  match spec.validate with
  | .error reason => .error (.invalidSpecification reason)
  | .ok () =>
    if spec.scoreDigest ≠ host.valuation.digest then .error .scoreDigestMismatch
    else match host.rules? spec with
    | none => .error .stakeRuleMismatch
    | some _ =>
      match st.study id with
      | some _ => .error .duplicateStudy
      | none =>
        match spec.budgetAccount with
        | none => .ok { st with studies := st.studies ++ [Study.registered id spec] }
        | some account =>
          match st.budget account with
          | none => .error .unknownAccount
          | some b =>
            if b.bound < st.charged account + spec.alpha then .error .budgetExceeded
            else .ok { st with
              studies := st.studies ++ [Study.registered id spec],
              errorBudgetCharges := st.errorBudgetCharges ++ [⟨account, id, spec.alpha⟩] }

/-- The arm and propensity of a unit enrolled with a ticket: for a
comparative design (`assigned`, or `paired` with an allocation), the
propensity at the evidence of the current accepted prefix and the arm it
decides with the ticket; none otherwise, so that no other design records an
arm. -/
def assignment (host : Host Outcome) (st : Store) (s : Study) (ticket : Ticket) :
    Except Error (Option Arm × Option Rat) :=
  if (s.specification.design = .assigned ∨ s.specification.design = .paired) ∧
      s.specification.allocation.isSome then
    match host.rules? s.specification with
    | none => .error .stakeRuleMismatch
    | some rules =>
      let ev := match s.specification.allocation with
        | some (.fixed _) => 1
        | _ => evidenceOf (s.specification.wealthFrom rules (st.latestEvaluation s.id) (inputs st s))
      let p := propensity s.specification ev
      .ok (some (armOf p ticket), some p)
  else .ok (none, none)

/-- Enrolls a unit: the study must be registered and the host's valuation
the one it names, since the enrollment-scope exclusion rule is the
valuation's; the unit must not be enrolled; the ordinal is the count of
enrollments, selection is decided by the ticket, and the arm and propensity
by the allocation. An enrollment-scope exclusion the host's valuation makes
from the enrollment data is appended now, since the data is not persisted,
and must name a rule registered with that scope. Enrollment continues after
a terminal decision. -/
def enroll (host : Host Outcome) (id : StudyId) (unit : UnitId) (data : EnrollmentData)
    (ticket : Ticket) (st : Store) : Except Error (Enrollment × Store) :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    if host.valuation.digest ≠ s.scoreDigest then .error .scoreDigestMismatch
    else match st.enrollment id unit with
    | some _ => .error .duplicateUnit
    | none =>
      match assignment host st s ticket with
      | .error err => .error err
      | .ok (arm, prop) =>
        let e : Enrollment :=
          ⟨(st.enrollments id).length, unit, ticket, selected s.specification ticket, arm, prop⟩
        match host.valuation.excludeAtEnrollment data with
        | none => .ok (e, { st with enrollmentRows := st.enrollmentRows ++ [(id, e)] })
        | some rule =>
          if (⟨rule, .enrollment⟩ : ExclusionRule) ∈ s.specification.exclusions then
            .ok (e, { st with
              enrollmentRows := st.enrollmentRows ++ [(id, e)],
              exclusionRows := st.exclusionRows ++ [(id, ⟨unit, rule⟩)] })
          else .error (.unregisteredRule rule)

/-- Scores a unit: the study must be registered and the host's valuation the
one it names; the unit must be enrolled and selected; `paired` takes the arm
of the outcome and no other design takes one; the unit must have no score for
the arm. Under `direct` the value is a nonnegative e-factor stored as is;
under every other design the stored value is the score clipped to the
study's bound, with `clipped` recording whether the clip changed it. Scoring
continues after a terminal decision. -/
def score (host : Host Outcome) (id : StudyId) (unit : UnitId) (arm : Option Arm) (value : Rat)
    (st : Store) : Except Error Store :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    if host.valuation.digest ≠ s.scoreDigest then .error .scoreDigestMismatch
    else match st.enrollment id unit with
    | none => .error .notEnrolled
    | some e =>
      match e.selected with
      | false => .error .notSelected
      | true =>
        if s.specification.design = .paired ∧ arm = none then .error .armRequired
        else if s.specification.design ≠ .paired ∧ arm.isSome then .error .armNotAllowed
        else if (st.scores id unit).any (fun r => Decidable.decide (r.arm = arm)) then
          .error .alreadyScored
        else if s.specification.design = .direct then
          if value < 0 then .error .negativeEFactor
          else .ok { st with scoreRows := st.scoreRows ++ [(id, ⟨unit, arm, value, false⟩)] }
        else
          .ok { st with
            scoreRows := st.scoreRows ++ [(id, ⟨unit, arm, clip s.specification.bound value,
              Decidable.decide (clip s.specification.bound value ≠ value)⟩)] }

/-- The baseline-scope exclusion of a unit under `paired`, read from the
stored score of its baseline arm: the registered rule the host's valuation
names, if one; a refusal when it names a rule not registered with that scope;
none otherwise and under every other design. -/
def baselineExclusion (host : Host Outcome) (s : Study) (rows : List Score) :
    Except Error (Option String) :=
  match s.specification.design, baselineScore? rows with
  | .paired, some b =>
    match host.valuation.excludeByBaseline b with
    | none => .ok none
    | some rule =>
      if (⟨rule, .baselineOutcome⟩ : ExclusionRule) ∈ s.specification.exclusions then .ok (some rule)
      else .error (.unregisteredRule rule)
  | _, _ => .ok none

/-- Admits a unit or reports its exclusion: the study must be registered and
the host's valuation the one it names, since the baseline-scope exclusion
rule is the valuation's; the unit must be enrolled; an excluded unit's rule
is reported without change; the unit must not be admitted, must be
selected, and its enrollment and score rows must yield its input
(`inputOf`: complete scores for the design and, under `assigned`, the
enrollment's arm and propensity), refused otherwise as `scoresIncomplete`;
then a baseline-scope exclusion under `paired` is appended and reported;
otherwise the unit is admitted at the next position. Admission continues
after a terminal decision. Admitting in outcome-completion order rather than
enrollment order can break `AssignmentExogenous` under arm-dependent latency
or attrition. -/
def admit (host : Host Outcome) (id : StudyId) (unit : UnitId) (st : Store) :
    Except Error (Option String × Store) :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    if host.valuation.digest ≠ s.scoreDigest then .error .scoreDigestMismatch
    else match st.enrollment id unit with
    | none => .error .notEnrolled
    | some e =>
      match st.excluded id unit with
      | some rule => .ok (some rule, st)
      | none =>
        if st.admitted id unit then .error .alreadyAdmitted
        else match e.selected with
        | false => .error .notSelected
        | true =>
          match inputOf s.specification.design e (st.scores id unit) with
          | none => .error .scoresIncomplete
          | some _ =>
            match baselineExclusion host s (st.scores id unit) with
            | .error err => .error err
            | .ok (some rule) =>
              .ok (some rule, { st with exclusionRows := st.exclusionRows ++ [(id, ⟨unit, rule⟩)] })
            | .ok none =>
              .ok (none, { st with
                admissionRows := st.admissionRows ++ [(id, ⟨(st.admissions id).length, unit⟩)] })

/-- The decision of an evaluation of a study with evidence `ev` after `n`
admissions: the decision of the stored row the study's terminal evaluation
finds, when one is set and found, and the specification's decision
otherwise. Under `Store.Invariant.terminal` the row is found exactly when
the terminal evaluation is set. -/
def decisionOf (st : Store) (s : Study) (n : Nat) (ev : Rat) (verdicts : List Verdict) : Decision :=
  match s.terminalEvaluation.bind st.evaluation with
  | some t => t.decision
  | none => s.specification.decide n ev verdicts

/-- Evaluates a study: the study must be registered with its stake rules
available, the verdicts must name exactly the registered conditions, the
identity must be new, and no evaluation of the current accepted prefix may
be stored. The component wealths are continued from the latest stored
evaluation, the evidence is their mean, and the decision is the terminal
evaluation's when the study is terminal and the specification's otherwise.
The row is appended; a decision other than `continue` on an active study
makes it terminal with this evaluation. -/
def evaluate (host : Host Outcome) (id : StudyId) (verdicts : List Verdict)
    (evalId : EvaluationId) (st : Store) : Except Error (Evaluation × Store) :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    match host.rules? s.specification with
    | none => .error .stakeRuleMismatch
    | some rules =>
      if verdictsMatch s.specification.conditions verdicts = false then .error .verdictsMismatch
      else if (st.evaluation evalId).isSome then .error .duplicateEvaluation
      else
        let pre := inputs st s
        let n := pre.length
        if (st.evaluations id).any (fun e => Decidable.decide (e.prefixLength = n)) then
          .error .alreadyEvaluated
        else
          let components := s.specification.wealthFrom rules (st.latestEvaluation s.id) pre
          let prefixDigest := digest pre
          let ev := evidenceOf components
          let decision := decisionOf st s n ev verdicts
          let row : Evaluation := ⟨evalId, n, prefixDigest, components, ev, verdicts, decision, runtimeDigest⟩
          let st₁ : Store := { st with evaluationRows := st.evaluationRows ++ [(id, row)] }
          if s.terminalEvaluation = none ∧ decision ≠ .continue then
            .ok (row, st₁.markTerminal id evalId)
          else .ok (row, st₁)

/-- Resumes a study without changing the store. When the latest stored
evaluation matches the length and digest of the current accepted prefix,
it is returned and the given identity is ignored. Otherwise the identity
must name no stored evaluation in any study. The rebuilt evaluation uses
that identity, the components continued by `StudySpec.wealthFrom` or rebuilt
from scratch, the latest verdicts, and the terminal decision when the study
is terminal and `continue` otherwise. It is not stored and decides nothing
without the host's verdicts. -/
def resume (host : Host Outcome) (id : StudyId) (evalId : EvaluationId) (st : Store) :
    Except Error Evaluation :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    match host.rules? s.specification with
    | none => .error .stakeRuleMismatch
    | some rules =>
      let pre := inputs st s
      let prefixDigest := digest pre
      let rebuild (cache : Option Evaluation) (verdicts : List Verdict) : Except Error Evaluation :=
        if (st.evaluation evalId).isSome then .error .duplicateEvaluation
        else
          let terminal : Decision :=
            match s.terminalEvaluation.bind st.evaluation with
            | some t => t.decision
            | none => .continue
          let components := s.specification.wealthFrom rules cache pre
          .ok ⟨evalId, pre.length, prefixDigest, components, evidenceOf components, verdicts,
            terminal, runtimeDigest⟩
      match st.latestEvaluation id with
      | some l =>
        if l.prefixLength = pre.length ∧ l.prefixDigest = prefixDigest then .ok l
        else rebuild (if l.prefixLength < pre.length then some l else none) l.verdicts
      | none => rebuild none []

/-- A successful resumption returns the latest stored evaluation with the
current prefix length and digest, or uses the supplied identity, which
names no stored evaluation in any study. -/
theorem resume_identity {host : Host Outcome} {st : Store} {id : StudyId} {s : Study}
    {evalId : EvaluationId} {e : Evaluation} (hs : st.study id = some s)
    (h : st.resume host id evalId = .ok e) :
    (st.latestEvaluation id = some e ∧ e.prefixLength = (inputs st s).length ∧
      e.prefixDigest = digest (inputs st s)) ∨
    (e.id = evalId ∧ st.evaluation evalId = none) := by
  unfold resume at h
  rw [hs] at h
  dsimp only at h
  split at h
  · cases h
  split at h
  rename_i l hl
  split at h
  · rename_i hmatch
    cases h
    exact Or.inl ⟨hl, hmatch⟩
  all_goals
    split at h
    · cases h
    rename_i hfresh
    cases h
    exact Or.inr ⟨rfl, Option.not_isSome_iff_eq_none.mp hfresh⟩

/-- Reads a study: its row with its enrollments, scores, admissions,
exclusions and evaluations. -/
def read (id : StudyId) (st : Store) : Except Error StudyView :=
  match st.study id with
  | none => .error .unknownStudy
  | some s =>
    .ok ⟨s, st.enrollments id, st.studyScores id, st.admissions id, st.exclusions id,
      st.evaluations id⟩

end Store

/-- One store-changing operation under a host that succeeded: the relation
between the store before and after. `resume` and `read` change nothing and
have no constructor. -/
inductive Step {Outcome : Type} (host : Host Outcome) (st : Store) : Store → Prop
  /-- A registration. -/
  | register (id : StudyId) (spec : StudySpec) {st' : Store}
      (h : st.register host id spec = .ok st') : Step host st st'
  /-- An enrollment. -/
  | enroll (id : StudyId) (unit : UnitId) (data : EnrollmentData) (ticket : Ticket)
      {e : Enrollment} {st' : Store}
      (h : st.enroll host id unit data ticket = .ok (e, st')) : Step host st st'
  /-- A score. -/
  | score (id : StudyId) (unit : UnitId) (arm : Option Arm) (value : Rat) {st' : Store}
      (h : st.score host id unit arm value = .ok st') : Step host st st'
  /-- An admission or exclusion. -/
  | admit (id : StudyId) (unit : UnitId) {r : Option String} {st' : Store}
      (h : st.admit host id unit = .ok (r, st')) : Step host st st'
  /-- An evaluation. -/
  | evaluate (id : StudyId) (verdicts : List Verdict) (evalId : EvaluationId) {e : Evaluation}
      {st' : Store} (h : st.evaluate host id verdicts evalId = .ok (e, st')) : Step host st st'

end Savi
