import Savi.Core.Basic
import Savi.Spec.Study
import Savi.Spec.Assign
import Savi.Spec.Host

/-!
# The store

The ten relations of the persistence schema as one value: the rows of each
relation, keyed by study where the schema keys them by study, with the
accessors the operations and the theorems read them through; the accepted
prefix as the admissions ordered by position; and the per-unit inputs of the
accepted prefix read from the enrollment and score rows.
-/

namespace Savi

/-- The status of a study: it moves from `active` to `terminal` once. -/
inductive Status
  /-- No terminal decision has been stored. -/
  | active
  /-- A terminal decision has been stored. -/
  | terminal
deriving DecidableEq, Repr

/-- The identity of a stored evaluation: canonical text the runtime draws
from its tickets. -/
structure EvaluationId where
  /-- The evaluation's text identity. -/
  value : String
deriving DecidableEq, Repr

/-- One row of `studies`. -/
structure Study where
  /-- The study's identity. -/
  id : StudyId
  /-- The registered specification, never updated. -/
  specification : StudySpec
  /-- The digest of the registered specification. -/
  specificationDigest : Digest
  /-- The identity of the host's value function, the specification's
  `scoreDigest` at registration. -/
  scoreDigest : Digest
  /-- The status, moved forward once. -/
  status : Status
  /-- The evaluation whose decision made the study terminal, set once. -/
  terminalEvaluation : Option EvaluationId
deriving DecidableEq, Repr

/-- The registered specification of a study. -/
abbrev Study.spec (s : Study) : StudySpec := s.specification

/-- One row of `scores`. -/
structure Score where
  /-- The unit. -/
  unit : UnitId
  /-- The arm the outcome belongs to; `none` except under `paired`. -/
  arm : Option Arm
  /-- The clipped score, or the e-factor under `direct`. -/
  value : Rat
  /-- Whether the stored value differs from the host's. -/
  clipped : Bool
deriving DecidableEq, Repr

/-- One row of `admissions`. -/
structure Admission where
  /-- The position in the accepted prefix, dense from 0. -/
  position : Nat
  /-- The unit. -/
  unit : UnitId
deriving DecidableEq, Repr

/-- One row of `exclusions`. -/
structure Exclusion where
  /-- The unit. -/
  unit : UnitId
  /-- The registered exclusion rule that excluded the unit. -/
  rule : String
deriving DecidableEq, Repr

/-- One row of `evaluations` with its components and verdicts: the
evaluation the library returns, its identity and the identity of the library
build. -/
structure Evaluation where
  /-- The evaluation's identity. -/
  id : EvaluationId
  /-- The length of the accepted prefix evaluated. -/
  prefixLength : Nat
  /-- The digest of the accepted prefix evaluated. -/
  prefixDigest : Digest
  /-- The exact wealth per stake component. -/
  components : List Rat
  /-- The mean of the components. -/
  evidence : Rat
  /-- The verdicts the host submitted, stored verbatim. -/
  verdicts : List Verdict
  /-- The decision. -/
  decision : Decision
  /-- The identity of the library build. -/
  runtimeDigest : Digest
deriving DecidableEq, Repr

/-- One row of `error_budgets`. -/
structure ErrorBudget where
  /-- The account. -/
  id : AccountId
  /-- The bound on the sum of the account's charges. -/
  bound : Rat
deriving DecidableEq, Repr

/-- One row of `error_budget_charges`. -/
structure ErrorBudgetCharge where
  /-- The account charged. -/
  account : AccountId
  /-- The study that charged it. -/
  study : StudyId
  /-- The charge: the study's `alpha`. -/
  alpha : Rat
deriving DecidableEq, Repr

/-- The ten relations: eight lists of rows, each row of a per-study relation
paired with its study, while evaluation components and verdicts are nested
in `Evaluation` and read through the derived relations
`Store.evaluationComponents` and `Store.verdicts`. Rows are appended in
operation order. Every accessor reads rows in row order. -/
structure Store where
  /-- The rows of `studies`. -/
  studies : List Study
  /-- The rows of `enrollments`, each with its study. -/
  enrollmentRows : List (StudyId × Enrollment)
  /-- The rows of `scores`, each with its study. -/
  scoreRows : List (StudyId × Score)
  /-- The rows of `admissions`, each with its study. -/
  admissionRows : List (StudyId × Admission)
  /-- The rows of `exclusions`, each with its study. -/
  exclusionRows : List (StudyId × Exclusion)
  /-- The rows of `evaluations`, each with its study. -/
  evaluationRows : List (StudyId × Evaluation)
  /-- The rows of `error_budgets`. -/
  errorBudgets : List ErrorBudget
  /-- The rows of `error_budget_charges`. -/
  errorBudgetCharges : List ErrorBudgetCharge
deriving Repr

/-- The store before any operation: no rows but the error budget accounts,
which exist before any operation and which no operation creates. -/
def Store.initial (budgets : List ErrorBudget) : Store := ⟨[], [], [], [], [], [], budgets, []⟩

namespace Store

/-- The rows of one study, in row order. -/
def rowsOf {α : Type} (rows : List (StudyId × α)) (id : StudyId) : List α :=
  (rows.filter fun r => Decidable.decide (r.1 = id)).map (·.2)

/-- The study row with the given identity. -/
def study (st : Store) (id : StudyId) : Option Study :=
  st.studies.find? fun s => Decidable.decide (s.id = id)

/-- The enrollments of a study, in row order. -/
def enrollments (st : Store) (id : StudyId) : List Enrollment := rowsOf st.enrollmentRows id

/-- The enrollment of a unit in a study. -/
def enrollment (st : Store) (id : StudyId) (unit : UnitId) : Option Enrollment :=
  (st.enrollments id).find? fun e => Decidable.decide (e.unit = unit)

/-- The score rows of a study, in row order. -/
def studyScores (st : Store) (id : StudyId) : List Score := rowsOf st.scoreRows id

/-- The score rows of a unit in a study, in row order. -/
def scores (st : Store) (id : StudyId) (unit : UnitId) : List Score :=
  (st.studyScores id).filter fun r => Decidable.decide (r.unit = unit)

/-- The admissions of a study, in row order. -/
def admissions (st : Store) (id : StudyId) : List Admission := rowsOf st.admissionRows id

/-- The exclusions of a study, in row order. -/
def exclusions (st : Store) (id : StudyId) : List Exclusion := rowsOf st.exclusionRows id

/-- The evaluations of a study, in row order. -/
def evaluations (st : Store) (id : StudyId) : List Evaluation := rowsOf st.evaluationRows id

/-- The `score_digest` column of a study row. -/
def scoreDigest (st : Store) (id : StudyId) : Option Digest := (st.study id).map Study.scoreDigest

/-- The evaluation row with the given identity. -/
def evaluation (st : Store) (evalId : EvaluationId) : Option Evaluation :=
  (st.evaluationRows.find? fun r => Decidable.decide (r.2.id = evalId)).map (·.2)

/-- The derived relation `evaluation_components`: the index and wealth of
every stake component of an evaluation. -/
def evaluationComponents (st : Store) (evalId : EvaluationId) : List (Nat × Rat) :=
  match st.evaluation evalId with
  | none => []
  | some e => (List.range e.components.length).zip e.components

/-- The derived relation `verdicts`: the verdicts of an evaluation. -/
def verdicts (st : Store) (evalId : EvaluationId) : List Verdict :=
  match st.evaluation evalId with
  | none => []
  | some e => e.verdicts

/-- The evaluation of a study with the greatest prefix length, the later row
on ties. -/
def latestEvaluation (st : Store) (id : StudyId) : Option Evaluation :=
  (st.evaluations id).foldl
    (fun acc e => match acc with
      | none => some e
      | some a => if a.prefixLength ≤ e.prefixLength then some e else some a)
    none

/-- The rule that excluded a unit of a study, if one did. -/
def excluded (st : Store) (id : StudyId) (unit : UnitId) : Option String :=
  ((st.exclusions id).find? fun x => Decidable.decide (x.unit = unit)).map Exclusion.rule

/-- Whether a unit of a study is admitted. -/
def admitted (st : Store) (id : StudyId) (unit : UnitId) : Bool :=
  (st.admissions id).any fun a => Decidable.decide (a.unit = unit)

/-- The sum of an account's charges. -/
def charged (st : Store) (account : AccountId) : Rat :=
  ((st.errorBudgetCharges.filter fun c => Decidable.decide (c.account = account)).map
    ErrorBudgetCharge.alpha).sum

/-- The error budget of an account. -/
def budget (st : Store) (account : AccountId) : Option ErrorBudget :=
  st.errorBudgets.find? fun b => Decidable.decide (b.id = account)

/-- A row belongs to a study's rows exactly when it is stored with that
study. -/
theorem mem_rowsOf {α : Type} (rows : List (StudyId × α)) (id : StudyId) (x : α) :
    x ∈ rowsOf rows id ↔ (id, x) ∈ rows := by
  unfold rowsOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro ⟨r, ⟨hr, hid⟩, hx⟩
    cases r
    simp only at hid hx
    subst hid hx
    exact hr
  · intro h
    exact ⟨(id, x), ⟨h, rfl⟩, rfl⟩

/-- Appending one row appends it to the rows of its study and to no
other. -/
theorem rowsOf_append {α : Type} (rows : List (StudyId × α)) (r : StudyId × α) (id : StudyId) :
    rowsOf (rows ++ [r]) id = rowsOf rows id ++ (if r.1 = id then [r.2] else []) := by
  unfold rowsOf
  rw [List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- The study row found by an identity is stored and has that identity. -/
theorem study_eq_some {st : Store} {id : StudyId} {s : Study} (h : st.study id = some s) :
    s ∈ st.studies ∧ s.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- No study row has an identity exactly when none is found by it. -/
theorem study_eq_none {st : Store} {id : StudyId} :
    st.study id = none ↔ ∀ s ∈ st.studies, s.id ≠ id := by
  unfold study
  simp [List.find?_eq_none]

/-- The enrollment found for a unit is among the study's enrollments and is
of that unit. -/
theorem enrollment_eq_some {st : Store} {id : StudyId} {unit : UnitId} {e : Enrollment}
    (h : st.enrollment id unit = some e) : e ∈ st.enrollments id ∧ e.unit = unit :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- No enrollment of a unit exists exactly when none is found. -/
theorem enrollment_eq_none {st : Store} {id : StudyId} {unit : UnitId} :
    st.enrollment id unit = none ↔ ∀ e ∈ st.enrollments id, e.unit ≠ unit := by
  unfold enrollment
  simp [List.find?_eq_none]

/-- A score row is among a unit's rows exactly when it is among the study's
rows and is of that unit. -/
theorem mem_scores {st : Store} {id : StudyId} {unit : UnitId} {r : Score} :
    r ∈ st.scores id unit ↔ r ∈ st.studyScores id ∧ r.unit = unit := by
  unfold scores
  simp [List.mem_filter]

/-- The latest evaluation of a study is one of its evaluations. -/
theorem latestEvaluation_mem {st : Store} {id : StudyId} {l : Evaluation}
    (h : st.latestEvaluation id = some l) : l ∈ st.evaluations id := by
  unfold latestEvaluation at h
  have key : ∀ (rows : List Evaluation) (acc : Option Evaluation),
      rows.foldl (fun acc e => match acc with
        | none => some e
        | some a => if a.prefixLength ≤ e.prefixLength then some e else some a) acc = some l →
      acc = some l ∨ l ∈ rows := by
    intro rows
    induction rows with
    | nil =>
      intro acc h
      exact Or.inl h
    | cons x t ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h' | h'
      · cases acc with
        | none =>
          change some x = some l at h'
          exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj h').symm))
        | some a =>
          change (if a.prefixLength ≤ x.prefixLength then some x else some a) = some l at h'
          split at h'
          · exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj h').symm))
          · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem x h')
  rcases key _ _ h with h' | h'
  · cases h'
  · exact h'

/-- No exclusion of a unit exists exactly when no rule is found for it. -/
theorem excluded_eq_none {st : Store} {id : StudyId} {unit : UnitId} :
    st.excluded id unit = none ↔ ∀ x ∈ st.exclusions id, x.unit ≠ unit := by
  unfold excluded
  simp [List.find?_eq_none]

/-- The rule found for a unit is the rule of one of the study's exclusions
of that unit. -/
theorem excluded_eq_some {st : Store} {id : StudyId} {unit : UnitId} {rule : String}
    (h : st.excluded id unit = some rule) :
    ∃ x ∈ st.exclusions id, x.unit = unit ∧ x.rule = rule := by
  unfold excluded at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hrule⟩ := h
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, hrule⟩

/-- A unit is not admitted exactly when no admission is of it. -/
theorem admitted_eq_false {st : Store} {id : StudyId} {unit : UnitId} :
    st.admitted id unit = false ↔ ∀ a ∈ st.admissions id, a.unit ≠ unit := by
  unfold admitted
  simp

/-- The evaluation found by an identity is stored with some study and has
that identity. -/
theorem evaluation_eq_some {st : Store} {evalId : EvaluationId} {e : Evaluation}
    (h : st.evaluation evalId = some e) :
    ∃ id, (id, e) ∈ st.evaluationRows ∧ e.id = evalId := by
  unfold evaluation at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨id, e'⟩, hr, he⟩ := h
  simp only at he
  subst he
  exact ⟨id, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩

/-- No evaluation row has an identity exactly when none is found by it. -/
theorem evaluation_eq_none {st : Store} {evalId : EvaluationId} :
    st.evaluation evalId = none ↔ ∀ id e, (id, e) ∈ st.evaluationRows → e.id ≠ evalId := by
  unfold evaluation
  simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, Prod.forall]

/-- The budget found for an account is stored and is of that account. -/
theorem budget_eq_some {st : Store} {account : AccountId} {b : ErrorBudget}
    (h : st.budget account = some b) : b ∈ st.errorBudgets ∧ b.id = account :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Appending one charge adds its `alpha` to its account's sum and to no
other. -/
theorem charged_append (st : Store) (c : ErrorBudgetCharge) (account : AccountId) :
    charged { st with errorBudgetCharges := st.errorBudgetCharges ++ [c] } account =
      st.charged account + if c.account = account then c.alpha else 0 := by
  unfold charged
  simp only [List.filter_append, List.map_append, List.sum_append, List.filter_cons,
    List.filter_nil, decide_eq_true_eq]
  split <;> simp [Rat.add_zero]

end Store

/-- Stable insertion by position: an admission is placed before the first
admission whose position exceeds its own. -/
def insertByPosition (a : Admission) : List Admission → List Admission
  | [] => [a]
  | b :: l => if a.position < b.position then a :: b :: l else b :: insertByPosition a l

/-- The accepted prefix: the admissions ordered by position, stably. -/
def acceptedPrefix (adm : List Admission) : List Admission :=
  adm.foldl (fun acc a => insertByPosition a acc) []

/-- Insertion by position adds the inserted admission and keeps the others. -/
theorem mem_insertByPosition (a : Admission) (l : List Admission) (x : Admission) :
    x ∈ insertByPosition a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertByPosition]
  | cons b t ih =>
    unfold insertByPosition
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- Insertion by position adds one admission. -/
theorem length_insertByPosition (a : Admission) (l : List Admission) :
    (insertByPosition a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    unfold insertByPosition
    split
    · rfl
    · simp only [List.length_cons, ih]

/-- Inserting an admission whose position is at least every position present
appends it. -/
theorem insertByPosition_eq_append (a : Admission) (l : List Admission)
    (h : ∀ b ∈ l, b.position ≤ a.position) : insertByPosition a l = l ++ [a] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    unfold insertByPosition
    have hb : ¬ a.position < b.position := Nat.not_lt.mpr (h b List.mem_cons_self)
    rw [ite_eq_right hb, ih fun x hx => h x (List.mem_cons_of_mem b hx)]
    rfl

/-- Folding insertion by position over admissions keeps the accumulated
admissions and adds the folded ones. -/
private theorem mem_foldl_insertByPosition (adm acc : List Admission) (x : Admission) :
    x ∈ adm.foldl (fun acc a => insertByPosition a acc) acc ↔ x ∈ acc ∨ x ∈ adm := by
  induction adm generalizing acc with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, mem_insertByPosition]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-- Folding insertion by position over admissions adds one admission per
admission folded. -/
private theorem length_foldl_insertByPosition (adm acc : List Admission) :
    (adm.foldl (fun acc a => insertByPosition a acc) acc).length = acc.length + adm.length := by
  induction adm generalizing acc with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, ih, length_insertByPosition, List.length_cons]
    omega

/-- The accepted prefix holds exactly the admissions. -/
theorem mem_acceptedPrefix (adm : List Admission) (a : Admission) :
    a ∈ acceptedPrefix adm ↔ a ∈ adm := by
  unfold acceptedPrefix
  rw [mem_foldl_insertByPosition]
  simp

/-- The accepted prefix has one entry per admission. -/
theorem length_acceptedPrefix (adm : List Admission) : (acceptedPrefix adm).length = adm.length := by
  unfold acceptedPrefix
  rw [length_foldl_insertByPosition]
  simp

/-- Admitting a unit at a position at least every position present appends
it to the accepted prefix. -/
theorem acceptedPrefix_append (adm : List Admission) (a : Admission)
    (h : ∀ b ∈ adm, b.position ≤ a.position) :
    acceptedPrefix (adm ++ [a]) = acceptedPrefix adm ++ [a] := by
  unfold acceptedPrefix
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact insertByPosition_eq_append a _ fun b hb =>
    h b ((mem_acceptedPrefix adm b).mp hb)

/-- The first score row without an arm, if any. -/
def singleScore? (rows : List Score) : Option Rat :=
  (rows.find? fun r => Decidable.decide (r.arm = none)).map Score.value

/-- The first score row of the baseline arm, if any. -/
def baselineScore? (rows : List Score) : Option Rat :=
  (rows.find? fun r => Decidable.decide (r.arm = some .baseline)).map Score.value

/-- The first score row of the candidate arm, if any. -/
def candidateScore? (rows : List Score) : Option Rat :=
  (rows.find? fun r => Decidable.decide (r.arm = some .candidate)).map Score.value

/-- Whether a unit's score rows are complete for a design: `paired` needs a
baseline and a candidate row, every other design one row without an arm. -/
def scoresComplete (design : Design) (rows : List Score) : Bool :=
  match design with
  | .paired => (baselineScore? rows).isSome && (candidateScore? rows).isSome
  | _ => (singleScore? rows).isSome

/-- The per-unit input of one admitted unit from its enrollment and score
rows, when they are complete: under `direct` and `scored` the single value;
under `paired` candidate minus baseline; under `assigned` the enrollment's
arm and propensity with the single value. That the single value under
`assigned` is the host's score of the outcome produced under the recorded
arm is a modeling assumption at the host boundary: the runtime never sees
the outcome, and the arm is read from the enrollment row alone. -/
def inputOf (design : Design) (e : Enrollment) (rows : List Score) : Option Input :=
  match design with
  | .direct => (singleScore? rows).map Input.direct
  | .scored => (singleScore? rows).map Input.scored
  | .paired => do
      let b ← baselineScore? rows
      let c ← candidateScore? rows
      pure (.paired (c - b))
  | .assigned => do
      let d ← singleScore? rows
      let a ← e.arm
      let p ← e.propensity
      pure (.assigned a p d)

/-- The per-unit inputs of the accepted prefix of a study, in position order,
omitting units without an enrollment or with incomplete scores; under
`Store.Invariant` none is omitted (`inputs_length`). -/
def inputs (st : Store) (s : Study) : List Input :=
  (acceptedPrefix (st.admissions s.id)).filterMap fun a =>
    (st.enrollment s.id a.unit).bind fun e => inputOf s.specification.design e (st.scores s.id a.unit)

/-- A found row is still found after appending a row. -/
theorem find?_append_singleton_of_isSome {α : Type} {p : α → Bool} {l : List α}
    (h : (l.find? p).isSome = true) (x : α) : (l ++ [x]).find? p = l.find? p := by
  rw [List.find?_append]
  cases hl : l.find? p with
  | none => rw [hl] at h; cases h
  | some a => rfl

/-- The inputs a design reads from complete score rows are unchanged by
appending a row. -/
theorem inputOf_append {design : Design} {e : Enrollment} {rows : List Score}
    (h : (inputOf design e rows).isSome = true) (r : Score) :
    inputOf design e (rows ++ [r]) = inputOf design e rows := by
  cases design with
  | direct =>
    simp only [inputOf, singleScore?, Option.isSome_map] at h ⊢
    rw [find?_append_singleton_of_isSome h]
  | scored =>
    simp only [inputOf, singleScore?, Option.isSome_map] at h ⊢
    rw [find?_append_singleton_of_isSome h]
  | paired =>
    simp only [inputOf, baselineScore?, candidateScore?] at h ⊢
    cases hb : rows.find? fun r => Decidable.decide (r.arm = some .baseline) with
    | none => simp [hb] at h
    | some b =>
      cases hc : rows.find? fun r => Decidable.decide (r.arm = some .candidate) with
      | none => simp [hb, hc] at h
      | some c =>
        rw [find?_append_singleton_of_isSome (by rw [hb]; rfl),
          find?_append_singleton_of_isSome (by rw [hc]; rfl), hb, hc]
  | assigned =>
    simp only [inputOf, singleScore?] at h ⊢
    cases hd : rows.find? fun r => Decidable.decide (r.arm = none) with
    | none => simp [hd] at h
    | some d => rw [find?_append_singleton_of_isSome (by rw [hd]; rfl), hd]

/-- Score rows that yield an input for a design are complete for it. The
converse fails under `assigned`, whose input also needs the enrollment's arm
and propensity. -/
theorem scoresComplete_of_inputOf {design : Design} {e : Enrollment} {rows : List Score}
    (h : (inputOf design e rows).isSome = true) : scoresComplete design rows = true := by
  cases design with
  | direct => simpa [inputOf, scoresComplete] using h
  | scored => simpa [inputOf, scoresComplete] using h
  | paired =>
    simp only [inputOf, scoresComplete, Bool.and_eq_true] at h ⊢
    cases hb : baselineScore? rows with
    | none => simp [hb] at h
    | some b =>
      cases hc : candidateScore? rows with
      | none => simp [hb, hc] at h
      | some c => simp
  | assigned =>
    simp only [inputOf, scoresComplete] at h ⊢
    cases hd : singleScore? rows with
    | none => simp [hd] at h
    | some d => simp

/-- Complete score rows stay complete when a row is appended. -/
theorem scoresComplete_append {design : Design} {rows : List Score}
    (h : scoresComplete design rows = true) (r : Score) :
    scoresComplete design (rows ++ [r]) = true := by
  cases design with
  | paired =>
    simp only [scoresComplete, baselineScore?, candidateScore?, Option.isSome_map,
      Bool.and_eq_true] at h ⊢
    rw [find?_append_singleton_of_isSome h.1, find?_append_singleton_of_isSome h.2]
    exact h
  | direct =>
    simp only [scoresComplete, singleScore?, Option.isSome_map] at h ⊢
    rw [find?_append_singleton_of_isSome h]
    exact h
  | scored =>
    simp only [scoresComplete, singleScore?, Option.isSome_map] at h ⊢
    rw [find?_append_singleton_of_isSome h]
    exact h
  | assigned =>
    simp only [scoresComplete, singleScore?, Option.isSome_map] at h ⊢
    rw [find?_append_singleton_of_isSome h]
    exact h

/-- What `read` returns: the study row with its enrollments, scores,
admissions, exclusions and evaluations, the components and verdicts of each
evaluation nested in it. -/
structure StudyView where
  /-- The study row. -/
  study : Study
  /-- The enrollments, in row order. -/
  enrollments : List Enrollment
  /-- The score rows, in row order. -/
  scores : List Score
  /-- The admissions, in row order. -/
  admissions : List Admission
  /-- The exclusions, in row order. -/
  exclusions : List Exclusion
  /-- The evaluations, in row order. -/
  evaluations : List Evaluation
deriving DecidableEq, Repr

end Savi
