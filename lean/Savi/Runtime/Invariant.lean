import Savi.Runtime.Ops
import Savi.Runtime.Checks

/-!
# The invariant of a store built by the operations

The properties the operations maintain, as one proposition over the store;
the store before any operation has them (`Store.Invariant.initial`) and every
operation preserves them (`Store.Invariant.step`, in `Savi.Runtime.Preservation`).
It implies the checks below. The separate `Store.ChargesComplete` property
in `Savi.Runtime.Preservation` accounts for the `chargesComplete` check.
-/

namespace Savi

/-- Two elements of a list with the same image under a function whose images
have no duplicate are equal. -/
theorem eq_of_nodup_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hf : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', hf.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨x, hx', hf⟩) h.1
    · exact ih h.2 hx' hy'

/-- In a list whose images under a function have no duplicate, the first
element with the image of a member is that member. -/
theorem find?_eq_some_of_nodup_map {α β : Type} [DecidableEq β] {f : α → β} {l : List α}
    (h : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun y => Decidable.decide (f y = f x)) = some x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : f a ≠ f x := fun heq => h.1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      simp only [hne, decide_false]
      exact ih h.2 hx

/-- Filtering a list through a function that is `some` on every element keeps
its length. -/
theorem length_filterMap_of_isSome {α β : Type} {f : α → Option β} {l : List α}
    (h : ∀ a ∈ l, (f a).isSome = true) : (l.filterMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons]
    have ha := h a List.mem_cons_self
    cases hfa : f a with
    | none => rw [hfa] at ha; cases ha
    | some b =>
      rw [List.length_cons, List.length_cons, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- The properties of a store the operations maintain. A store the
operations built has them (`Store.Invariant.initial`, `Store.Invariant.step`).
On a persisted store, that its rows were written by the operations is the
named modeling assumption; its checkable consequences are the `Bool`
predicates of `Savi.Runtime.Checks`, each shown to hold under the invariant
by its `_of_invariant` theorem. -/
structure Store.Invariant (st : Store) : Prop where
  /-- Study identities are distinct. -/
  studiesDistinct : (st.studies.map Study.id).Nodup
  /-- Every registered specification is valid. -/
  studiesValid : ∀ s ∈ st.studies, s.specification.Valid
  /-- Every study row's specification digest is the digest of its
  specification. -/
  specificationDigests : ∀ s ∈ st.studies, s.specificationDigest = specificationDigest s.specification
  /-- Every study row's score digest is its specification's. -/
  scoreDigests : ∀ s ∈ st.studies, s.scoreDigest = s.specification.scoreDigest
  /-- A study is terminal exactly when a terminal evaluation is set. -/
  statusTerminal : ∀ s ∈ st.studies, s.status = .terminal ↔ s.terminalEvaluation.isSome
  /-- Every enrollment row names a registered study. -/
  enrollmentsRegistered : ∀ id e, (id, e) ∈ st.enrollmentRows → ∃ s ∈ st.studies, s.id = id
  /-- The ordinals of a study's enrollments are `0, 1, ...` in row order. -/
  enrollmentsDense : ∀ id,
    (st.enrollments id).map Enrollment.ordinal = List.range (st.enrollments id).length
  /-- A unit is enrolled at most once in a study. -/
  unitsDistinct : ∀ id, ((st.enrollments id).map Enrollment.unit).Nodup
  /-- Every enrollment records the selection its ticket decides under the
  registered specification. -/
  selectionRecorded : ∀ s ∈ st.studies, ∀ e ∈ st.enrollments s.id,
    e.selected = selected s.specification e.ticket
  /-- Every enrollment records an arm exactly when it records a
  propensity. -/
  armsWithPropensity : ∀ id, ∀ e ∈ st.enrollments id, e.arm.isSome = e.propensity.isSome
  /-- Every recorded arm is the one the recorded propensity decides with the
  ticket. -/
  armsFromTickets : ∀ id, ∀ e ∈ st.enrollments id, ∀ a p,
    e.arm = some a → e.propensity = some p → a = armOf p e.ticket
  /-- Every recorded propensity of a registered study lies strictly between
  `0` and `1`. It lies inside `[f, 1 - f]` under an adaptive allocation
  with floor `f` and equals the ticket-grid propensity under a fixed allocation. -/
  propensitiesRecorded : ∀ s ∈ st.studies, ∀ e ∈ st.enrollments s.id, ∀ p,
    e.propensity = some p →
      0 < p ∧ p < 1 ∧
        (∀ f, s.specification.allocation = some (.adaptive f) → f ≤ p ∧ p ≤ 1 - f) ∧
        (∀ c, s.specification.allocation = some (.fixed c) → p = propensity s.specification 1)
  /-- Every recorded propensity lies on the ticket grid: it is `k / 2^53` for
  a natural `k` with `0 < k < 2^53`, as `propensity` records it
  (`propensity_grid`), so that the fraction of tickets the recorded arm rule
  assigns the candidate arm is the propensity itself. -/
  propensitiesOnGrid : ∀ id, ∀ e ∈ st.enrollments id, ∀ p,
    e.propensity = some p → ∃ k : Nat, 0 < k ∧ k < 2 ^ 53 ∧ p = k / 2 ^ 53
  /-- Every score row is of an enrolled, selected unit. -/
  scoresEnrolled : ∀ id, ∀ r ∈ st.studyScores id,
    ∃ e ∈ st.enrollments id, e.unit = r.unit ∧ e.selected = true
  /-- A unit has at most one score row per arm. -/
  scoresDistinct : ∀ id unit, ((st.scores id unit).map Score.arm).Nodup
  /-- Under `direct` every stored value is nonnegative; under every other
  design it is clipped to the study's bound. -/
  scoresBounded : ∀ s ∈ st.studies, ∀ r ∈ st.studyScores s.id,
    (s.specification.design = .direct → 0 ≤ r.value) ∧
      (s.specification.design ≠ .direct → r.value = clip s.specification.bound r.value)
  /-- Every admitted unit is enrolled and selected. -/
  admissionsEnrolled : ∀ id, ∀ a ∈ st.admissions id,
    ∃ e ∈ st.enrollments id, e.unit = a.unit ∧ e.selected = true
  /-- The positions of a study's admissions are `0, 1, ...` once ordered. -/
  admissionsDense : ∀ id,
    (acceptedPrefix (st.admissions id)).map Admission.position = List.range (st.admissions id).length
  /-- A unit is admitted at most once. -/
  admissionsDistinct : ∀ id, ((st.admissions id).map Admission.unit).Nodup
  /-- Every admitted unit has an enrollment and complete scores yielding its
  input. -/
  admissionsScored : ∀ s ∈ st.studies, ∀ a ∈ st.admissions s.id, ∃ e ∈ st.enrollments s.id,
    e.unit = a.unit ∧ (inputOf s.specification.design e (st.scores s.id a.unit)).isSome
  /-- Every excluded unit is enrolled. -/
  exclusionsEnrolled : ∀ id, ∀ x ∈ st.exclusions id, ∃ e ∈ st.enrollments id, e.unit = x.unit
  /-- A unit is excluded at most once. -/
  exclusionsDistinct : ∀ id, ((st.exclusions id).map Exclusion.unit).Nodup
  /-- No unit is both admitted and excluded. -/
  admittedNotExcluded : ∀ id u,
    u ∈ (st.admissions id).map Admission.unit → u ∉ (st.exclusions id).map Exclusion.unit
  /-- Every evaluation row names a registered study. -/
  evaluationsRegistered : ∀ id e, (id, e) ∈ st.evaluationRows → ∃ s ∈ st.studies, s.id = id
  /-- Evaluation identities are distinct across the store. -/
  evaluationIdsDistinct : (st.evaluationRows.map fun r => r.2.id).Nodup
  /-- A study has at most one evaluation per prefix length. -/
  evaluationsDistinct : ∀ id, ((st.evaluations id).map Evaluation.prefixLength).Nodup
  /-- Every evaluation claims a prefix of the current accepted prefix by
  length and digest. -/
  evaluationsPrefix : ∀ s ∈ st.studies, ∀ e ∈ st.evaluations s.id,
    e.prefixLength ≤ (inputs st s).length ∧
      e.prefixDigest = digest ((inputs st s).take e.prefixLength)
  /-- Every evaluation's evidence is the mean of its components. -/
  evaluationsEvidence : ∀ id, ∀ e ∈ st.evaluations id, e.evidence = evidenceOf e.components
  /-- Under a constant grid, every evaluation's components are the component
  wealths after the prefix it claims under the grid's rules. -/
  evaluationsComponents : ∀ s ∈ st.studies, ∀ exponents,
    s.specification.stakes = .constantGrid exponents → ∀ e ∈ st.evaluations s.id,
      e.components =
        s.specification.evaluate s.specification.stakes.rules ((inputs st s).take e.prefixLength)
  /-- Every evaluation carries the digest of the library build. -/
  evaluationsRuntime : ∀ id, ∀ e ∈ st.evaluations id, e.runtimeDigest = runtimeDigest
  /-- Every evaluation of a study without a terminal evaluation decides
  `continue`. -/
  active : ∀ s ∈ st.studies, s.terminalEvaluation = none →
    ∀ e ∈ st.evaluations s.id, e.decision = .continue
  /-- The terminal evaluation of a study is stored, decides other than
  `continue`, every evaluation of a shorter prefix decides `continue`, and
  every evaluation of a prefix at least as long repeats its decision. -/
  terminal : ∀ s ∈ st.studies, ∀ tid, s.terminalEvaluation = some tid →
    ∃ t ∈ st.evaluations s.id, t.id = tid ∧ t.decision ≠ .continue ∧
      ∀ e ∈ st.evaluations s.id, (e.prefixLength < t.prefixLength → e.decision = .continue) ∧
        (t.prefixLength ≤ e.prefixLength → e.decision = t.decision)
  /-- Each evaluation names exactly the registered conditions. -/
  evaluationsVerdicts : ∀ s ∈ st.studies, ∀ e ∈ st.evaluations s.id,
    verdictsMatch s.specification.conditions e.verdicts = true
  /-- Every decision through the terminal prefix, or throughout an active
  study, is the specification's decision on the recorded evidence and verdicts.
  A terminal pointer names a non-continuing evaluation of the same study. -/
  evaluationsDecided : ∀ s ∈ st.studies, match s.terminalEvaluation with
    | none => ∀ e ∈ st.evaluations s.id,
      e.decision = s.specification.decide e.prefixLength e.evidence e.verdicts
    | some tid => ∃ t ∈ st.evaluations s.id, t.id = tid ∧ t.decision ≠ .continue ∧
      ∀ e ∈ st.evaluations s.id, e.prefixLength ≤ t.prefixLength →
        e.decision = s.specification.decide e.prefixLength e.evidence e.verdicts
  /-- Error budget account identities are distinct. -/
  budgetsDistinct : (st.errorBudgets.map ErrorBudget.id).Nodup
  /-- Every error budget account has a nonnegative bound. -/
  budgetsNonneg : ∀ b ∈ st.errorBudgets, 0 ≤ b.bound
  /-- Every charge is a registered study's `alpha` on the account its
  specification names. -/
  chargesRegistered : ∀ c ∈ st.errorBudgetCharges, ∃ s ∈ st.studies,
    s.id = c.study ∧ s.specification.budgetAccount = some c.account ∧ c.alpha = s.specification.alpha
  /-- Each study charges at most once. -/
  chargesDistinct : (st.errorBudgetCharges.map ErrorBudgetCharge.study).Nodup
  /-- Every charge names an existing account. -/
  chargesAccounts : ∀ c ∈ st.errorBudgetCharges, ∃ b ∈ st.errorBudgets, b.id = c.account
  /-- The charges of every account stay within its bound. -/
  chargesBounded : ∀ b ∈ st.errorBudgets, st.charged b.id ≤ b.bound

/-- The store before any operation has the invariant when its error budget
accounts pass `budgetsDistinct` and `budgetsNonneg`. -/
theorem Store.Invariant.initial (budgets : List ErrorBudget)
    (hd : Savi.budgetsDistinct (Store.initial budgets) = true)
    (hn : Savi.budgetsNonneg (Store.initial budgets) = true) : (Store.initial budgets).Invariant := by
  unfold Savi.budgetsDistinct Store.initial at hd
  unfold Savi.budgetsNonneg Store.initial at hn
  simp only [decide_eq_true_eq] at hd
  simp only [decide_eq_true_eq, List.all_eq_true] at hn
  have nomem : ∀ {α : Type} (x : α), x ∉ ([] : List α) := fun _ hx => nomatch hx
  exact
    { studiesDistinct := List.Pairwise.nil
      studiesValid := fun s hs => absurd hs (nomem s)
      specificationDigests := fun s hs => absurd hs (nomem s)
      scoreDigests := fun s hs => absurd hs (nomem s)
      statusTerminal := fun s hs => absurd hs (nomem s)
      enrollmentsRegistered := fun _ _ he => absurd he (nomem _)
      enrollmentsDense := fun _ => rfl
      unitsDistinct := fun _ => List.Pairwise.nil
      selectionRecorded := fun s hs => absurd hs (nomem s)
      armsWithPropensity := fun _ e he => absurd he (nomem e)
      armsFromTickets := fun _ e he => absurd he (nomem e)
      propensitiesRecorded := fun s hs => absurd hs (nomem s)
      propensitiesOnGrid := fun _ e he => absurd he (nomem e)
      scoresEnrolled := fun _ r hr => absurd hr (nomem r)
      scoresDistinct := fun _ _ => List.Pairwise.nil
      scoresBounded := fun s hs => absurd hs (nomem s)
      admissionsEnrolled := fun _ a ha => absurd ha (nomem a)
      admissionsDense := fun _ => rfl
      admissionsDistinct := fun _ => List.Pairwise.nil
      admissionsScored := fun s hs => absurd hs (nomem s)
      exclusionsEnrolled := fun _ x hx => absurd hx (nomem x)
      exclusionsDistinct := fun _ => List.Pairwise.nil
      admittedNotExcluded := fun _ u hu => absurd hu (nomem u)
      evaluationsRegistered := fun _ _ he => absurd he (nomem _)
      evaluationIdsDistinct := List.Pairwise.nil
      evaluationsDistinct := fun _ => List.Pairwise.nil
      evaluationsPrefix := fun s hs => absurd hs (nomem s)
      evaluationsEvidence := fun _ e he => absurd he (nomem e)
      evaluationsComponents := fun s hs => absurd hs (nomem s)
      evaluationsRuntime := fun _ e he => absurd he (nomem e)
      active := fun s hs => absurd hs (nomem s)
      terminal := fun s hs => absurd hs (nomem s)
      evaluationsVerdicts := fun s hs => absurd hs (nomem s)
      evaluationsDecided := fun s hs => absurd hs (nomem s)
      budgetsDistinct := hd
      budgetsNonneg := hn
      chargesRegistered := fun c hc => absurd hc (nomem c)
      chargesDistinct := List.Pairwise.nil
      chargesAccounts := fun c hc => absurd hc (nomem c)
      chargesBounded := fun b hb => by
        unfold Store.charged
        simp only [Store.initial, List.filter_nil, List.map_nil, List.sum_nil]
        exact hn b hb }

/-- A registered study row is the row its identity finds. -/
theorem Store.Invariant.study_of_mem {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : st.study s.id = some s :=
  find?_eq_some_of_nodup_map hst.studiesDistinct hs

/-- An enrolled unit's enrollment is the row its unit finds. -/
theorem Store.Invariant.enrollment_of_mem {st : Store} (hst : st.Invariant) {id : StudyId}
    {e : Enrollment} (he : e ∈ st.enrollments id) : st.enrollment id e.unit = some e :=
  find?_eq_some_of_nodup_map (hst.unitsDistinct id) he

/-- A stored evaluation is the row its identity finds across all studies. -/
theorem Store.Invariant.evaluation_of_mem {st : Store} (hst : st.Invariant) {id : StudyId}
    {e : Evaluation} (he : e ∈ st.evaluations id) : st.evaluation e.id = some e :=
  congrArg (Option.map Prod.snd) (find?_eq_some_of_nodup_map hst.evaluationIdsDistinct
    ((Store.mem_rowsOf _ _ _).mp he))

/-- Under the invariant, every admission of a registered study contributes
one input. -/
theorem inputs_length {st : Store} (hst : st.Invariant) {s : Study} (hs : s ∈ st.studies) :
    (inputs st s).length = (st.admissions s.id).length := by
  unfold inputs
  rw [length_filterMap_of_isSome, length_acceptedPrefix]
  intro a ha
  obtain ⟨e, he, hunit, hinput⟩ :=
    hst.admissionsScored s hs a ((mem_acceptedPrefix _ a).mp ha)
  rw [← hunit, hst.enrollment_of_mem he, Option.bind_some, hunit]
  exact hinput

/-- Under the invariant, every evaluation row names a registered study whose
specification digest is the digest of its registered specification
(`Store.Invariant.evaluationsRegistered` and
`Store.Invariant.specificationDigests`, carried by `Store.Invariant.step`).
For a persisted store the checkable form is the shipped check
`specificationDigestsRecorded`
(`sql/queries/check_specification_digests_recorded.sql`), whose unfolding is
`evaluation_binds_spec_of_check`. -/
theorem evaluation_binds_spec {st : Store} (hst : st.Invariant) (id : StudyId) (e : Evaluation)
    (he : e ∈ st.evaluations id) :
    ∃ s ∈ st.studies, s.id = id ∧ s.specificationDigest = specificationDigest s.specification := by
  obtain ⟨s, hs, hid⟩ := hst.evaluationsRegistered id e ((Store.mem_rowsOf _ _ _).mp he)
  exact ⟨s, hs, hid, hst.specificationDigests s hs⟩

/-- On a store that passes `specificationDigestsRecorded`, every evaluation
row names a registered study whose specification digest is the digest of its
registered specification: the unfolding of the check, the form a persisted
store is held to by `sql/queries/check_specification_digests_recorded.sql`. -/
theorem evaluation_binds_spec_of_check (st : Store) (id : StudyId) (e : Evaluation)
    (h : specificationDigestsRecorded st id = true) (he : e ∈ st.evaluations id) :
    ∃ s ∈ st.studies, s.id = id ∧ s.specificationDigest = specificationDigest s.specification := by
  unfold specificationDigestsRecorded at h
  cases hs : st.study id with
  | none =>
    rw [hs, List.isEmpty_iff] at h
    rw [h] at he
    cases he
  | some s =>
    rw [hs, decide_eq_true_eq] at h
    obtain ⟨hmem, hid⟩ := Store.study_eq_some hs
    exact ⟨s, hmem, hid, h⟩

/-- On a store that passes `armsFromTickets`, every recorded arm is the one
the recorded propensity decides with the enrollment ticket. -/
theorem arms_from_tickets (st : Store) (s : Study) (e : Enrollment)
    (h : armsFromTickets st s.id = true) (he : e ∈ st.enrollments s.id) {a : Arm} {p : Rat}
    (harm : e.arm = some a) (hp : e.propensity = some p) : a = armOf p e.ticket := by
  have := List.all_eq_true.mp h e he
  simp only [harm, hp, decide_eq_true_eq] at this
  exact this

/-- On a store that passes `propensitiesOnGrid`, every recorded propensity
lies on the ticket grid: it is `k / 2^53` for a natural `k` with
`0 < k < 2^53`, the unfolding of the check, the form a persisted store is
held to by `sql/queries/check_propensities_on_grid.sql`. -/
theorem propensities_on_grid (st : Store) (id : StudyId) (e : Enrollment)
    (h : propensitiesOnGrid st id = true) (he : e ∈ st.enrollments id) {p : Rat}
    (hp : e.propensity = some p) : ∃ k : Nat, 0 < k ∧ k < 2 ^ 53 ∧ p = k / 2 ^ 53 := by
  unfold propensitiesOnGrid at h
  have := List.all_eq_true.mp h e he
  simp only [hp, decide_eq_true_eq] at this
  exact ⟨_, this⟩

/-- Under the invariant, no unit is both admitted and excluded: `admit`
appends an admission only for a unit with no exclusion and an exclusion only
for a unit with no admission, and `enroll` excludes only a unit it enrolls
then (`Store.Invariant.admittedNotExcluded`, carried by
`Store.Invariant.step`). -/
theorem admit_excludes_disjoint {st : Store} (hst : st.Invariant) (s : Study) (u : UnitId) :
    ¬ (u ∈ (st.admissions s.id).map Admission.unit ∧ u ∈ (st.exclusions s.id).map Exclusion.unit) :=
  fun ⟨hu, hx⟩ => hst.admittedNotExcluded s.id u hu hx

/-- On a store that passes `admittedNotExcluded`, no unit is both admitted
and excluded: the unfolding of the check, the form a persisted store is held
to by `sql/queries/check_admitted_not_excluded.sql`. -/
theorem admit_excludes_disjoint_of_check (st : Store) (s : Study) (u : UnitId)
    (h : admittedNotExcluded st s.id = true) :
    ¬ (u ∈ (st.admissions s.id).map Admission.unit ∧ u ∈ (st.exclusions s.id).map Exclusion.unit) := by
  intro ⟨hu, hx⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  obtain ⟨x, hx, hxu⟩ := List.mem_map.mp hx
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) x hx
  rw [decide_eq_true_eq] at this
  exact this hxu

/-- Under the invariant, every evaluation stored at a prefix at least as long
as one that decides other than `continue` repeats its decision: an evaluation
deciding other than `continue` is the terminal evaluation or stored after it
(`Store.Invariant.active`), and every evaluation at a prefix at least as long
as the terminal one's repeats its decision (`Store.Invariant.terminal`), both
carried by `Store.Invariant.step`. -/
theorem terminal_absorbing {st : Store} (hst : st.Invariant) (s : Study) (e e' : Evaluation)
    (he : e ∈ st.evaluations s.id) (he' : e' ∈ st.evaluations s.id)
    (hle : e.prefixLength ≤ e'.prefixLength) (ht : e.decision ≠ .continue) :
    e'.decision = e.decision := by
  obtain ⟨s₀, hs₀, hid⟩ := hst.evaluationsRegistered s.id e ((Store.mem_rowsOf _ _ _).mp he)
  rw [← hid] at he he'
  cases hterm : s₀.terminalEvaluation with
  | none => exact absurd (hst.active s₀ hs₀ hterm e he) ht
  | some tid =>
    obtain ⟨t, _, _, _, hall⟩ := hst.terminal s₀ hs₀ tid hterm
    have hte : t.prefixLength ≤ e.prefixLength :=
      Nat.le_of_not_lt fun hlt' => ht ((hall e he).1 hlt')
    rw [(hall e he).2 hte, (hall e' he').2 (Nat.le_trans hte hle)]

/-- On a store that passes `evaluationsAbsorbing`, every evaluation stored at
a prefix at least as long as one that decides other than `continue` repeats
its decision: the unfolding of the check, the form a persisted store is held
to by `sql/queries/check_evaluations_absorbing.sql`. -/
theorem terminal_absorbing_of_check (st : Store) (s : Study) (e e' : Evaluation)
    (h : evaluationsAbsorbing st s.id = true) (he : e ∈ st.evaluations s.id)
    (he' : e' ∈ st.evaluations s.id) (hle : e.prefixLength ≤ e'.prefixLength)
    (ht : e.decision ≠ .continue) : e'.decision = e.decision := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h e he) e' he'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (hc | hlt) | heq
  · exact absurd hc ht
  · exact absurd hlt (Nat.not_lt.mpr hle)
  · exact heq

private theorem prefixWealth_eq_of_components {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {rules : List (List Input → Rat)}
    (hc : ∀ e ∈ st.evaluations s.id,
      e.components = s.specification.evaluate rules ((inputs st s).take e.prefixLength)) :
    (prefixWealth st s rules).2 = s.specification.evaluate rules (inputs st s) := by
  unfold prefixWealth
  dsimp only
  split
  · rename_i l hl
    have hlmem := Store.latestEvaluation_mem hl
    obtain ⟨h1, h2⟩ := hst.evaluationsPrefix s hs l hlmem
    exact evaluateWith_eq_of_sound _ _ _ _ h1 h2 (hc l hlmem)
  · rfl

private theorem resume_components_eq_of_components {Outcome : Type} {host : Host Outcome}
    {st : Store} (hst : st.Invariant) {s : Study} (hs : s ∈ st.studies)
    {rules : List (List Input → Rat)} (hr : host.rules? s.specification = some rules)
    (hc : ∀ e ∈ st.evaluations s.id,
      e.components = s.specification.evaluate rules ((inputs st s).take e.prefixLength))
    {evalId : EvaluationId} {e : Evaluation} (h : st.resume host s.id evalId = .ok e) :
    e.components = s.specification.evaluate rules (inputs st s) := by
  unfold Store.resume at h
  rw [hst.study_of_mem hs] at h
  dsimp only at h
  rw [hr] at h
  dsimp only at h
  split at h
  · rename_i l hl
    have hlmem := Store.latestEvaluation_mem hl
    obtain ⟨h1, h2⟩ := hst.evaluationsPrefix s hs l hlmem
    have hcl := hc l hlmem
    split at h
    · rename_i hmatch
      cases h
      rw [hcl, hmatch.1, List.take_length]
    · split at h <;> cases h
      split
      · rw [Host.wealthFrom_eq hr]
        exact evaluateWith_eq_of_sound _ _ _ _ h1 h2 hcl
      · rw [Host.wealthFrom_eq hr]
  · split at h <;> cases h
    rw [Host.wealthFrom_eq hr]

/-- Under the invariant, for a registered study with a constant grid, the
component wealths `prefixWealth` reads through the latest stored evaluation
are the component wealths of the accepted prefix under the grid's rules. -/
theorem prefixWealth_eq_evaluate {st : Store} (hst : st.Invariant) {s : Study} (hs : s ∈ st.studies)
    {exponents : List Nat} (hex : s.specification.stakes = .constantGrid exponents) :
    (prefixWealth st s s.specification.stakes.rules).2 =
      s.specification.evaluate s.specification.stakes.rules (inputs st s) :=
  prefixWealth_eq_of_components hst hs (hst.evaluationsComponents s hs exponents hex)

/-- Under the invariant, for a registered study with a constant grid, the
components of the evaluation `resume` returns are the component wealths of
the accepted prefix under the grid's rules: whether the stored row is
returned, continued from its cached components, or rebuilt from scratch. -/
theorem resume_components_eq {Outcome : Type} {host : Host Outcome} {st : Store}
    (hst : st.Invariant) {s : Study} (hs : s ∈ st.studies) {exponents : List Nat}
    (hex : s.specification.stakes = .constantGrid exponents) {evalId : EvaluationId}
    {e : Evaluation} (h : st.resume host s.id evalId = .ok e) :
    e.components = s.specification.evaluate s.specification.stakes.rules (inputs st s) :=
  resume_components_eq_of_components hst hs (by unfold Host.rules?; rw [hex])
    (hst.evaluationsComponents s hs exponents hex) h

/-- Under `host`, every stored evaluation's components are the component
wealths of the prefix it claims under the rules the host resolves. -/
def Store.HostSound {Outcome : Type} (host : Host Outcome) (st : Store) : Prop :=
  ∀ s ∈ st.studies, ∀ rules, host.rules? s.specification = some rules →
    ∀ e ∈ st.evaluations s.id,
      e.components = s.specification.evaluate rules ((inputs st s).take e.prefixLength)

/-- The store before any operation is host-sound. -/
theorem Store.HostSound.initial {Outcome : Type} (host : Host Outcome)
    (budgets : List ErrorBudget) : Store.HostSound host (Store.initial budgets) :=
  fun _ hs => nomatch hs

/-- `prefixWealth_eq_evaluate` under the rules the host resolves, for either
stake policy. -/
theorem prefixWealth_eq_evaluate_of_hostSound {Outcome : Type} {host : Host Outcome} {st : Store}
    (hst : st.Invariant) (hh : Store.HostSound host st) {s : Study} (hs : s ∈ st.studies)
    {rules : List (List Input → Rat)} (hr : host.rules? s.specification = some rules) :
    (prefixWealth st s rules).2 = s.specification.evaluate rules (inputs st s) :=
  prefixWealth_eq_of_components hst hs (hh s hs rules hr)

/-- `resume_components_eq` under the rules the host resolves, for either
stake policy. -/
theorem resume_components_eq_of_hostSound {Outcome : Type} {host : Host Outcome} {st : Store}
    (hst : st.Invariant) (hh : Store.HostSound host st) {s : Study} (hs : s ∈ st.studies)
    {rules : List (List Input → Rat)} (hr : host.rules? s.specification = some rules)
    {evalId : EvaluationId} {e : Evaluation} (h : st.resume host s.id evalId = .ok e) :
    e.components = s.specification.evaluate rules (inputs st s) :=
  resume_components_eq_of_components hst hs hr (hh s hs rules hr) h

/-- A store with the invariant passes `enrollmentsDense` for every study. -/
theorem enrollmentsDense_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    enrollmentsDense st id = true :=
  decide_eq_true (hst.enrollmentsDense id)

/-- A store with the invariant passes `admissionsScored` for every registered
study. -/
theorem admissionsScored_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : admissionsScored st s = true := by
  unfold admissionsScored
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨e, _, _, hinput⟩ := hst.admissionsScored s hs a ha
  exact scoresComplete_of_inputOf hinput

/-- A store with the invariant passes `valuationFixed` for every registered
study. -/
theorem valuationFixed_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : valuationFixed st s = true := by
  unfold valuationFixed Store.scoreDigest
  rw [hst.study_of_mem hs, Option.map_some, hst.scoreDigests s hs]
  exact decide_eq_true rfl

/-- A store with the invariant passes `admissionsDense` for every study. -/
theorem admissionsDense_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    admissionsDense st id = true :=
  decide_eq_true (hst.admissionsDense id)

/-- A store with the invariant passes `armsFromTickets` for every study. -/
theorem armsFromTickets_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    armsFromTickets st id = true := by
  unfold armsFromTickets
  rw [List.all_eq_true]
  intro e he
  have hboth := hst.armsWithPropensity id e he
  have harm := hst.armsFromTickets id e he
  cases ha : e.arm with
  | none =>
    cases hp : e.propensity with
    | none => rfl
    | some p => rw [ha, hp] at hboth; cases hboth
  | some a =>
    cases hp : e.propensity with
    | none => rw [ha, hp] at hboth; cases hboth
    | some p => exact decide_eq_true (harm a p ha hp)

/-- A store with the invariant passes `selectionRecorded` for every
registered study. -/
theorem selectionRecorded_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : selectionRecorded st s = true := by
  unfold selectionRecorded
  rw [List.all_eq_true]
  intro e he
  exact decide_eq_true (hst.selectionRecorded s hs e he)

/-- A store with the invariant passes `propensitiesWithinFloor` for every
registered study. -/
theorem propensitiesWithinFloor_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : propensitiesWithinFloor st s = true := by
  unfold propensitiesWithinFloor
  rw [List.all_eq_true]
  intro e he
  cases hp : e.propensity with
  | none => rfl
  | some p =>
    obtain ⟨h1, h2, hf, hc⟩ := hst.propensitiesRecorded s hs e he p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases halloc : s.specification.allocation with
    | none => rfl
    | some a =>
      cases a with
      | fixed c => exact decide_eq_true (hc c halloc)
      | adaptive f => exact decide_eq_true (hf f halloc)

/-- A store with the invariant passes `propensitiesOnGrid` for every study,
by `Store.Invariant.propensitiesOnGrid`. -/
theorem propensitiesOnGrid_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    propensitiesOnGrid st id = true := by
  unfold propensitiesOnGrid
  rw [List.all_eq_true]
  intro e he
  cases hp : e.propensity with
  | none => rfl
  | some p =>
    obtain ⟨k, h0, h1, hpk⟩ := hst.propensitiesOnGrid id e he p hp
    have hk : (p * 2 ^ 53).num.toNat = k := by
      rw [hpk, Rat.div_mul_cancel (by decide), Rat.num_natCast, Int.toNat_natCast]
    simp only [hk]
    exact decide_eq_true ⟨h0, h1, hpk⟩

/-- A store with the invariant passes `inputsComplete` for every registered
study, by `inputs_length`. -/
theorem inputsComplete_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : inputsComplete st s = true :=
  decide_eq_true (inputs_length hst hs)

/-- A store with the invariant passes `admittedNotExcluded` for every
study. -/
theorem admittedNotExcluded_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    admittedNotExcluded st id = true := by
  unfold admittedNotExcluded
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro x hx
  exact decide_eq_true fun hxu =>
    hst.admittedNotExcluded id a.unit (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨x, hx, hxu⟩)

/-- A store with the invariant passes `evaluationsAbsorbing` for every study,
by `terminal_absorbing`. -/
theorem evaluationsAbsorbing_of_invariant {st : Store} (hst : st.Invariant) (id : StudyId) :
    evaluationsAbsorbing st id = true := by
  unfold evaluationsAbsorbing
  rw [List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro e' he'
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases ht : e.decision = .continue
  · exact Or.inl (Or.inl ht)
  by_cases hlt : e'.prefixLength < e.prefixLength
  · exact Or.inl (Or.inr hlt)
  obtain ⟨s₀, hs₀, hid⟩ := hst.evaluationsRegistered id e ((Store.mem_rowsOf _ _ _).mp he)
  rw [← hid] at he he'
  exact Or.inr (terminal_absorbing hst s₀ e e' he he' (Nat.le_of_not_lt hlt) ht)

/-- A store with the invariant passes `budgetsDistinct`. -/
theorem budgetsDistinct_of_invariant {st : Store} (hst : st.Invariant) : budgetsDistinct st = true :=
  decide_eq_true hst.budgetsDistinct

/-- A store with the invariant passes `budgetsNonneg`. -/
theorem budgetsNonneg_of_invariant {st : Store} (hst : st.Invariant) : budgetsNonneg st = true := by
  unfold budgetsNonneg
  rw [List.all_eq_true]
  intro b hb
  exact decide_eq_true (hst.budgetsNonneg b hb)

/-- A store with the invariant passes `specificationDigestsRecorded` for
every identity: a registered study row carries the digest of its
specification (`Store.Invariant.specificationDigests`), and an identity that
finds no study row has no evaluation
(`Store.Invariant.evaluationsRegistered`). -/
theorem specificationDigestsRecorded_of_invariant {st : Store} (hst : st.Invariant)
    (id : StudyId) : specificationDigestsRecorded st id = true := by
  unfold specificationDigestsRecorded
  cases hs : st.study id with
  | none =>
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    intro e he
    obtain ⟨s, hsmem, hid⟩ := hst.evaluationsRegistered id e ((Store.mem_rowsOf _ _ _).mp he)
    exact Store.study_eq_none.mp hs s hsmem hid
  | some s =>
    exact decide_eq_true (hst.specificationDigests s (Store.study_eq_some hs).1)

/-- A store with the invariant passes `evaluationsDecided` for every
registered study. -/
theorem evaluationsDecided_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : evaluationsDecided st s = true := by
  unfold evaluationsDecided
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (hst.evaluationsVerdicts s hs), ?_⟩
  have hdec := hst.evaluationsDecided s hs
  cases ht : s.terminalEvaluation with
  | none =>
    rw [ht] at hdec
    exact List.all_eq_true.mpr fun e he => decide_eq_true (hdec e he)
  | some tid =>
    rw [ht] at hdec
    obtain ⟨t, htmem, htid, hne, hall⟩ := hdec
    refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨htid, hne⟩, List.all_eq_true.mpr ?_⟩
    intro e he
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Nat.lt_or_ge t.prefixLength e.prefixLength |>.imp_right (hall e he)

/-- A recorded rejection in a registered study has an evaluation at which
the specification rejects on the recorded evidence and a complete set of
registered verdicts, including when the rejection repeats a terminal decision. -/
theorem rejectNull_has_deciding_evaluation {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {e : Evaluation} (he : e ∈ st.evaluations s.id)
    (hreject : e.decision = .rejectNull) :
    ∃ t ∈ st.evaluations s.id, s.specification.decide t.prefixLength t.evidence t.verdicts =
      .rejectNull ∧ verdictsMatch s.specification.conditions t.verdicts = true := by
  have hdec := hst.evaluationsDecided s hs
  cases hp : s.terminalEvaluation with
  | none =>
    rw [hp] at hdec
    exact ⟨e, he, (hdec e he).symm.trans hreject, hst.evaluationsVerdicts s hs e he⟩
  | some tid =>
    rw [hp] at hdec
    obtain ⟨t, ht, htid, _, hall⟩ := hdec
    obtain ⟨u, hu, huid, _, hrepeats⟩ := hst.terminal s hs tid hp
    have htu : t = u := by
      apply Option.some.inj
      rw [← hst.evaluation_of_mem ht, ← hst.evaluation_of_mem hu, htid, huid]
    subst u
    have hle : t.prefixLength ≤ e.prefixLength := by
      apply Nat.le_of_not_lt
      intro hlt
      have hc := (hrepeats e he).1 hlt
      rw [hreject] at hc
      cases hc
    have htdec := (hrepeats e he).2 hle
    exact ⟨t, ht, (hall t ht (Nat.le_refl _)).symm.trans (htdec.symm.trans hreject),
      hst.evaluationsVerdicts s hs t ht⟩

/-- A recorded rejection in a host-sound store has an evaluation at which the
specification rejects on the evidence of its prefix under the host's rules. -/
theorem rejectNull_has_deciding_evaluation_rules {Outcome : Type} {host : Host Outcome}
    {st : Store} (hst : st.Invariant) (hh : Store.HostSound host st) {s : Study}
    (hs : s ∈ st.studies) {rules : List (List Input → Rat)}
    (hr : host.rules? s.specification = some rules) {e : Evaluation}
    (he : e ∈ st.evaluations s.id) (hreject : e.decision = .rejectNull) :
    ∃ t ∈ st.evaluations s.id, t.prefixLength ≤ (inputs st s).length ∧
      verdictsMatch s.specification.conditions t.verdicts = true ∧
      s.specification.decide t.prefixLength
        (s.specification.evidenceWith rules ((inputs st s).take t.prefixLength)) t.verdicts =
          .rejectNull := by
  obtain ⟨t, ht, hdec, hv⟩ := rejectNull_has_deciding_evaluation hst hs he hreject
  refine ⟨t, ht, (hst.evaluationsPrefix s hs t ht).1, hv, ?_⟩
  rw [← evidenceOf_evaluate, ← hh s hs rules hr t ht, ← hst.evaluationsEvidence s.id t ht]
  exact hdec

/-- A store with the invariant passes `scoresBounded` for every registered
study, by `Store.Invariant.scoresBounded`. -/
theorem scoresBounded_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : scoresBounded st s = true := by
  unfold scoresBounded
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨hdirect, hclip⟩ := hst.scoresBounded s hs r hr
  cases hd : s.specification.design with
  | direct => exact decide_eq_true (hdirect hd)
  | scored => exact decide_eq_true (hclip (by rw [hd]; decide))
  | paired => exact decide_eq_true (hclip (by rw [hd]; decide))
  | assigned => exact decide_eq_true (hclip (by rw [hd]; decide))

/-- A store with the invariant passes `evaluationsSound` for every registered
study. -/
theorem evaluationsSound_of_invariant {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) : evaluationsSound st s = true := by
  unfold evaluationsSound
  rw [List.all_eq_true]
  intro e he
  obtain ⟨hlen, hdigest⟩ := hst.evaluationsPrefix s hs e he
  have hev := hst.evaluationsEvidence s.id e he
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hlen, hdigest⟩, hev⟩, ?_⟩
  cases hstakes : s.specification.stakes with
  | constantGrid exponents =>
    have hc := hst.evaluationsComponents s hs exponents hstakes e he
    exact decide_eq_true hc
  | predictable _ _ => rfl

end Savi
