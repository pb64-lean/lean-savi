import Savi.Runtime.Invariant

/-!
# Preservation of the invariant

Every store-changing operation preserves `Store.Invariant`
(`Store.Invariant.step`), no operation changes a registered specification
(`specification_immutable`) or a terminal evaluation once set
(`terminal_set_once`), no operation removes an enrollment row
(`enrollment_persists`) or shortens the accepted prefix
(`acceptedPrefix_persists`), and `enrollmentsDense`, `admissionsScored` and
`valuationFixed` are preserved without the invariant, under the hypotheses
of their preservation theorems.
-/

namespace Savi

/-! ### Lists and rows -/

/-- A found row is still found after appending rows. -/
private theorem find?_append_of_isSome {α : Type} {p : α → Bool} {l : List α}
    (h : (l.find? p).isSome = true) (l' : List α) : (l ++ l').find? p = l.find? p := by
  rw [List.find?_append]
  cases hl : l.find? p with
  | none => rw [hl] at h; cases h
  | some a => rfl

/-- Filtering through functions that agree on a list gives the same list. -/
private theorem filterMap_congr {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- The images of a list with no duplicate stay so when one image not among
them is appended. -/
private theorem nodup_map_append_singleton {α β : Type} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) {x : α} (hx : ∀ y ∈ l, f y ≠ f x) : ((l ++ [x]).map f).Nodup := by
  rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  refine ⟨h, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_⟩
  intro a ha b hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_singleton.mp hb]
  exact hx y hy

/-- Membership in a list with one row appended. -/
private theorem mem_append_singleton {α : Type} {l : List α} {x y : α} :
    y ∈ l ++ [x] ↔ y ∈ l ∨ y = x := by
  rw [List.mem_append, List.mem_singleton]

/-- The rows of a study after appending a row of another study. -/
private theorem rowsOf_append_ne {α : Type} (rows : List (StudyId × α)) (r : StudyId × α)
    {id : StudyId} (h : r.1 ≠ id) : Store.rowsOf (rows ++ [r]) id = Store.rowsOf rows id := by
  rw [Store.rowsOf_append, ite_eq_right h, List.append_nil]

/-- The rows of a study after appending a row of that study. -/
private theorem rowsOf_append_eq {α : Type} (rows : List (StudyId × α)) (r : StudyId × α)
    {id : StudyId} (h : r.1 = id) : Store.rowsOf (rows ++ [r]) id = Store.rowsOf rows id ++ [r.2] := by
  rw [Store.rowsOf_append, ite_eq_left h]

/-- Clipping is idempotent. -/
private theorem clip_clip (bound x : Rat) : clip bound (clip bound x) = clip bound x := by
  unfold clip
  grind

/-- The score rows of a unit after appending a score row. -/
private theorem scores_append (st : Store) (id : StudyId) (r : Score) (id' : StudyId) (u : UnitId) :
    Store.scores { st with scoreRows := st.scoreRows ++ [(id, r)] } id' u =
      st.scores id' u ++ (if id = id' ∧ r.unit = u then [r] else []) := by
  unfold Store.scores Store.studyScores
  rw [Store.rowsOf_append, List.filter_append]
  congr 1
  by_cases h1 : id = id'
  · rw [ite_eq_left h1, List.filter_cons, List.filter_nil]
    by_cases h2 : r.unit = u
    · rw [ite_eq_left (decide_eq_true h2), ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right (by simp [h2]), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right h1, List.filter_nil, ite_eq_right (fun h => h1 h.1)]

/-- The study row an evaluation makes terminal keeps its identity. -/
private theorem markTerminal_id (id : StudyId) (evalId : EvaluationId) (a : Study) :
    (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId } else a).id =
      a.id := by
  split <;> rfl

/-- The study row an evaluation makes terminal keeps its specification. -/
private theorem markTerminal_specification (id : StudyId) (evalId : EvaluationId) (a : Study) :
    (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
      else a).specification = a.specification := by
  split <;> rfl

/-- The study row an evaluation makes terminal keeps its specification
digest. -/
private theorem markTerminal_specificationDigest (id : StudyId) (evalId : EvaluationId) (a : Study) :
    (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
      else a).specificationDigest = a.specificationDigest := by
  split <;> rfl

/-- The study row an evaluation makes terminal keeps its score digest. -/
private theorem markTerminal_scoreDigest (id : StudyId) (evalId : EvaluationId) (a : Study) :
    (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
      else a).scoreDigest = a.scoreDigest := by
  split <;> rfl

/-! ### Consequences of the invariant -/

/-- A study that is not registered has no rows. -/
private theorem no_rows_of_unregistered {st : Store} (hst : st.Invariant) {id : StudyId}
    (h : st.study id = none) :
    st.enrollments id = [] ∧ st.studyScores id = [] ∧ st.admissions id = [] ∧
      st.exclusions id = [] ∧ st.evaluations id = [] := by
  have hnew := Store.study_eq_none.mp h
  have henr : st.enrollments id = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro e he
    obtain ⟨s, hs, hid⟩ := hst.enrollmentsRegistered id e ((Store.mem_rowsOf _ _ _).mp he)
    exact hnew s hs hid
  refine ⟨henr, ?_, ?_, ?_, ?_⟩
  · rw [List.eq_nil_iff_forall_not_mem]
    intro r hr
    obtain ⟨e, he, _⟩ := hst.scoresEnrolled id r hr
    rw [henr] at he
    cases he
  · rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    obtain ⟨e, he, _⟩ := hst.admissionsEnrolled id a ha
    rw [henr] at he
    cases he
  · rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    obtain ⟨e, he, _⟩ := hst.exclusionsEnrolled id x hx
    rw [henr] at he
    cases he
  · rw [List.eq_nil_iff_forall_not_mem]
    intro e he
    obtain ⟨s, hs, hid⟩ := hst.evaluationsRegistered id e ((Store.mem_rowsOf _ _ _).mp he)
    exact hnew s hs hid

/-- Every position of an admission is below the count of admissions. -/
private theorem position_lt_of_dense {st : Store} (hst : st.Invariant) {id : StudyId}
    {a : Admission} (ha : a ∈ st.admissions id) : a.position < (st.admissions id).length := by
  have hmem : a.position ∈ (acceptedPrefix (st.admissions id)).map Admission.position :=
    List.mem_map_of_mem ((mem_acceptedPrefix _ a).mpr ha)
  rw [hst.admissionsDense id] at hmem
  exact List.mem_range.mp hmem

/-- The per-unit inputs of a study are unchanged when its admissions are,
the enrollment found for every admitted unit is, and the input of every
admitted unit from its enrollment and score rows is. -/
private theorem inputs_congr {st st' : Store} {s : Study}
    (hadm : st'.admissions s.id = st.admissions s.id)
    (henr : ∀ a ∈ st.admissions s.id, st'.enrollment s.id a.unit = st.enrollment s.id a.unit)
    (hsc : ∀ a ∈ st.admissions s.id, ∀ e, st.enrollment s.id a.unit = some e →
      inputOf s.specification.design e (st'.scores s.id a.unit) =
        inputOf s.specification.design e (st.scores s.id a.unit)) :
    inputs st' s = inputs st s := by
  unfold inputs
  rw [hadm]
  apply filterMap_congr
  intro a ha
  have ha' := (mem_acceptedPrefix _ a).mp ha
  rw [henr a ha']
  cases h : st.enrollment s.id a.unit with
  | none => rfl
  | some e =>
    rw [Option.bind_some, Option.bind_some]
    exact hsc a ha' e h

/-- Under the invariant, the enrollment found for an admitted unit of a
registered study is some. -/
private theorem enrollment_isSome_of_admitted {st : Store} (hst : st.Invariant) {id : StudyId}
    {a : Admission} (ha : a ∈ st.admissions id) : (st.enrollment id a.unit).isSome = true := by
  obtain ⟨e, he, hunit, _⟩ := hst.admissionsEnrolled id a ha
  rw [← hunit, hst.enrollment_of_mem he]
  rfl

/-! ### Registration -/

/-- The store after a successful registration. -/
private theorem register_ok {Outcome : Type} {host : Host Outcome} {id : StudyId}
    {spec : StudySpec} {st st' : Store} (h : st.register host id spec = .ok st') :
    spec.Valid ∧ st.study id = none ∧
      ∃ charges : List ErrorBudgetCharge,
        st' = { st with studies := st.studies ++ [Study.registered id spec],
                        errorBudgetCharges := st.errorBudgetCharges ++ charges } ∧
        (charges = [] ∧ spec.budgetAccount = none ∨ ∃ account b, spec.budgetAccount = some account ∧
          st.budget account = some b ∧ st.charged account + spec.alpha ≤ b.bound ∧
          charges = [⟨account, id, spec.alpha⟩]) := by
  unfold Store.register at h
  split at h
  · cases h
  rename_i hvalid
  have hv : spec.Valid := (validate_ok_iff_valid spec).mp hvalid
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hstudy
  split at h
  · rename_i haccount
    cases h
    exact ⟨hv, hstudy, [], by simp, Or.inl ⟨rfl, haccount⟩⟩
  · rename_i account haccount
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i hbound
        cases h
        exact ⟨hv, hstudy, [⟨account, id, spec.alpha⟩], rfl,
          Or.inr ⟨account, b, haccount, hb, Rat.not_lt.mp hbound, rfl⟩⟩

/-- Registration preserves the invariant. -/
private theorem step_register {Outcome : Type} {host : Host Outcome} {id : StudyId}
    {spec : StudySpec} {st st' : Store} (hst : st.Invariant)
    (h : st.register host id spec = .ok st') : st'.Invariant := by
  obtain ⟨hvalid, hstudy, charges, rfl, hcharges⟩ := register_ok h
  have hnew : ∀ s ∈ st.studies, s.id ≠ id := Store.study_eq_none.mp hstudy
  obtain ⟨hE, hS, hA, hX, hV⟩ := no_rows_of_unregistered hst hstudy
  have hmem : ∀ s, s ∈ st.studies ++ [Study.registered id spec] ↔
      s ∈ st.studies ∨ s = Study.registered id spec := fun s => mem_append_singleton
  have hnewmem : Study.registered id spec ∈ st.studies ++ [Study.registered id spec] :=
    (hmem _).mpr (Or.inr rfl)
  exact
    { studiesDistinct := nodup_map_append_singleton hst.studiesDistinct hnew
      studiesValid := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.studiesValid s hs
        · exact hvalid
      specificationDigests := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.specificationDigests s hs
        · rfl
      scoreDigests := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.scoreDigests s hs
        · rfl
      statusTerminal := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.statusTerminal s hs
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      enrollmentsRegistered := by
        intro id' e he
        obtain ⟨s, hs, hid⟩ := hst.enrollmentsRegistered id' e he
        exact ⟨s, (hmem s).mpr (Or.inl hs), hid⟩
      enrollmentsDense := hst.enrollmentsDense
      unitsDistinct := hst.unitsDistinct
      selectionRecorded := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.selectionRecorded s hs
        · intro e he
          have he' : e ∈ st.enrollments id := he
          rw [hE] at he'
          cases he'
      armsWithPropensity := hst.armsWithPropensity
      armsFromTickets := hst.armsFromTickets
      propensitiesOnGrid := hst.propensitiesOnGrid
      propensitiesRecorded := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.propensitiesRecorded s hs
        · intro e he
          have he' : e ∈ st.enrollments id := he
          rw [hE] at he'
          cases he'
      scoresEnrolled := hst.scoresEnrolled
      scoresDistinct := hst.scoresDistinct
      scoresBounded := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.scoresBounded s hs
        · intro r hr
          have hr' : r ∈ st.studyScores id := hr
          rw [hS] at hr'
          cases hr'
      admissionsEnrolled := hst.admissionsEnrolled
      admissionsDense := hst.admissionsDense
      admissionsDistinct := hst.admissionsDistinct
      admissionsScored := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.admissionsScored s hs
        · intro a ha
          have ha' : a ∈ st.admissions id := ha
          rw [hA] at ha'
          cases ha'
      exclusionsEnrolled := hst.exclusionsEnrolled
      exclusionsDistinct := hst.exclusionsDistinct
      admittedNotExcluded := hst.admittedNotExcluded
      evaluationsRegistered := by
        intro id' e he
        obtain ⟨s, hs, hid⟩ := hst.evaluationsRegistered id' e he
        exact ⟨s, (hmem s).mpr (Or.inl hs), hid⟩
      evaluationIdsDistinct := hst.evaluationIdsDistinct
      evaluationsDistinct := hst.evaluationsDistinct
      evaluationsPrefix := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.evaluationsPrefix s hs
        · intro e he
          have he' : e ∈ st.evaluations id := he
          rw [hV] at he'
          cases he'
      evaluationsEvidence := hst.evaluationsEvidence
      evaluationsComponents := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.evaluationsComponents s hs
        · intro _ _ e he
          have he' : e ∈ st.evaluations id := he
          rw [hV] at he'
          cases he'
      evaluationsRuntime := hst.evaluationsRuntime
      active := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.active s hs
        · intro _ e he
          have he' : e ∈ st.evaluations id := he
          rw [hV] at he'
          cases he'
      terminal := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.terminal s hs
        · intro tid htid
          cases htid
      evaluationsVerdicts := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.evaluationsVerdicts s hs
        · intro e he
          have he' : e ∈ st.evaluations id := he
          rw [hV] at he'
          cases he'
      evaluationsDecided := by
        intro s hs
        rcases (hmem s).mp hs with hs | rfl
        · exact hst.evaluationsDecided s hs
        · intro e he
          have he' : e ∈ st.evaluations id := he
          rw [hV] at he'
          cases he'
      budgetsDistinct := hst.budgetsDistinct
      budgetsNonneg := hst.budgetsNonneg
      chargesRegistered := by
        intro c hc
        rcases List.mem_append.mp hc with hcl | hcr
        · obtain ⟨s, hs, h1, h2, h3⟩ := hst.chargesRegistered c hcl
          exact ⟨s, (hmem s).mpr (Or.inl hs), h1, h2, h3⟩
        · rcases hcharges with ⟨rfl, _⟩ | ⟨account, b, haccount, hb, hbound, rfl⟩
          · cases hcr
          · rw [List.mem_singleton.mp hcr]
            exact ⟨Study.registered id spec, hnewmem, rfl, haccount, rfl⟩
      chargesDistinct := by
        rcases hcharges with ⟨rfl, _⟩ | ⟨account, b, _, _, _, rfl⟩
        · rw [List.append_nil]
          exact hst.chargesDistinct
        · refine nodup_map_append_singleton hst.chargesDistinct ?_
          intro c hc heq
          obtain ⟨s, hs, hid, _, _⟩ := hst.chargesRegistered c hc
          exact hnew s hs (hid.trans heq)
      chargesAccounts := by
        intro c hc
        rcases List.mem_append.mp hc with hcl | hcr
        · exact hst.chargesAccounts c hcl
        · rcases hcharges with ⟨rfl, _⟩ | ⟨account, b, _, hb, _, rfl⟩
          · cases hcr
          · rw [List.mem_singleton.mp hcr]
            exact ⟨b, (Store.budget_eq_some hb).1, (Store.budget_eq_some hb).2⟩
      chargesBounded := by
        intro b' hb'
        rcases hcharges with ⟨rfl, _⟩ | ⟨account, b, _, hb, hbound, rfl⟩
        · rw [List.append_nil]
          exact hst.chargesBounded b' hb'
        · have key : Store.charged { st with
                studies := st.studies ++ [Study.registered id spec],
                errorBudgetCharges := st.errorBudgetCharges ++ [⟨account, id, spec.alpha⟩] } b'.id =
              st.charged b'.id +
                if (⟨account, id, spec.alpha⟩ : ErrorBudgetCharge).account = b'.id then spec.alpha
                else 0 :=
            Store.charged_append st ⟨account, id, spec.alpha⟩ b'.id
          rw [key]
          split
          · rename_i heq
            simp only at heq
            obtain ⟨hbmem, hbid⟩ := Store.budget_eq_some hb
            have hbb : b = b' := eq_of_nodup_map hst.budgetsDistinct hbmem hb' (hbid.trans heq)
            subst hbb
            rw [← heq]
            exact hbound
          · rw [Rat.add_zero]
            exact hst.chargesBounded b' hb' }

/-! ### Enrollment -/

/-- The arm and propensity a successful assignment gives. -/
private theorem assignment_ok {Outcome : Type} {host : Host Outcome} {st : Store} {s : Study}
    {ticket : Ticket} {arm : Option Arm} {prop : Option Rat}
    (h : Store.assignment host st s ticket = .ok (arm, prop)) :
    (arm = none ∧ prop = none) ∨
      ∃ ev, arm = some (armOf (propensity s.specification ev) ticket) ∧
        prop = some (propensity s.specification ev) := by
  unfold Store.assignment at h
  split at h
  · split at h
    · cases h
    · cases h
      exact Or.inr ⟨_, rfl, rfl⟩
  · cases h
    exact Or.inl ⟨rfl, rfl⟩

/-- The store after a successful enrollment. -/
private theorem enroll_ok {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {data : EnrollmentData} {ticket : Ticket} {e : Enrollment} {st st' : Store}
    (h : st.enroll host id unit data ticket = .ok (e, st')) :
    ∃ s, st.study id = some s ∧ st.enrollment id unit = none ∧
      e.ordinal = (st.enrollments id).length ∧ e.unit = unit ∧ e.ticket = ticket ∧
      e.selected = selected s.specification ticket ∧
      ((e.arm = none ∧ e.propensity = none) ∨
        ∃ ev, e.arm = some (armOf (propensity s.specification ev) ticket) ∧
          e.propensity = some (propensity s.specification ev)) ∧
      ∃ exclusions : List (StudyId × Exclusion),
        st' = { st with enrollmentRows := st.enrollmentRows ++ [(id, e)],
                        exclusionRows := st.exclusionRows ++ exclusions } ∧
        (exclusions = [] ∨ ∃ rule, exclusions = [(id, ⟨unit, rule⟩)]) := by
  unfold Store.enroll at h
  split at h
  · cases h
  rename_i s hs
  split at h
  · cases h
  split at h
  · cases h
  rename_i henr
  split at h
  · cases h
  rename_i arm prop hassign
  have harm := assignment_ok hassign
  split at h
  · cases h
    exact ⟨s, hs, henr, rfl, rfl, rfl, rfl, harm, [], by simp, Or.inl rfl⟩
  · rename_i rule hrule
    split at h
    · cases h
      exact ⟨s, hs, henr, rfl, rfl, rfl, rfl, harm, [(id, ⟨unit, rule⟩)], rfl,
        Or.inr ⟨rule, rfl⟩⟩
    · cases h

/-- Enrollment preserves the invariant. -/
private theorem step_enroll {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {data : EnrollmentData} {ticket : Ticket} {e : Enrollment} {st st' : Store}
    (hst : st.Invariant) (h : st.enroll host id unit data ticket = .ok (e, st')) :
    st'.Invariant := by
  obtain ⟨s, hs, henr, hord, hunit, hticket, hsel, harm, exclusions, hst', hexcl⟩ := enroll_ok h
  obtain ⟨hsmem, hsid⟩ := Store.study_eq_some hs
  have hnotenr : ∀ e' ∈ st.enrollments id, e'.unit ≠ unit := Store.enrollment_eq_none.mp henr
  have hStudies : st'.studies = st.studies := by rw [hst']
  have hE : ∀ id', st'.enrollments id' = st.enrollments id' ++ (if id = id' then [e] else []) := by
    intro id'
    rw [hst']
    exact Store.rowsOf_append _ _ _
  have hX0 : exclusions = [] → ∀ id', st'.exclusions id' = st.exclusions id' := by
    intro hex id'
    rw [hst', hex, List.append_nil]
    rfl
  have hX1 : ∀ rule, exclusions = [(id, ⟨unit, rule⟩)] → ∀ id',
      st'.exclusions id' = st.exclusions id' ++ (if id = id' then [⟨unit, rule⟩] else []) := by
    intro rule hex id'
    rw [hst', hex]
    exact Store.rowsOf_append _ _ _
  have hEnr : ∀ id' u, (st.enrollment id' u).isSome = true →
      st'.enrollment id' u = st.enrollment id' u := by
    intro id' u hu
    unfold Store.enrollment
    rw [hE id']
    exact find?_append_of_isSome hu _
  have hinputs : ∀ s', inputs st' s' = inputs st s' := by
    intro s'
    refine inputs_congr (by rw [hst']; rfl) ?_ ?_
    · intro a ha
      exact hEnr _ _ (enrollment_isSome_of_admitted hst ha)
    · intro a _ e' _
      rw [hst']
      rfl
  have hunique : ∀ s' ∈ st.studies, s'.id = id → s' = s := fun s' hs' hid =>
    eq_of_nodup_map hst.studiesDistinct hs' hsmem (hid.trans hsid.symm)
  exact
    { studiesDistinct := by rw [hst']; exact hst.studiesDistinct
      studiesValid := by rw [hst']; exact hst.studiesValid
      specificationDigests := by rw [hst']; exact hst.specificationDigests
      scoreDigests := by rw [hst']; exact hst.scoreDigests
      statusTerminal := by rw [hst']; exact hst.statusTerminal
      enrollmentsRegistered := by
        intro id' e' he'
        rw [hst'] at he' ⊢
        rcases mem_append_singleton.mp he' with he' | he'
        · exact hst.enrollmentsRegistered id' e' he'
        · cases he'
          exact ⟨s, hsmem, hsid⟩
      enrollmentsDense := by
        intro id'
        rw [hE id']
        split
        · rename_i heq
          subst heq
          rw [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil, hord, hst.enrollmentsDense id, List.range_succ]
        · rw [List.append_nil]
          exact hst.enrollmentsDense id'
      unitsDistinct := by
        intro id'
        rw [hE id']
        split
        · rename_i heq
          subst heq
          refine nodup_map_append_singleton (hst.unitsDistinct id) ?_
          intro y hy
          rw [hunit]
          exact hnotenr y hy
        · rw [List.append_nil]
          exact hst.unitsDistinct id'
      selectionRecorded := by
        intro s' hs' e' he'
        rw [hStudies] at hs'
        rw [hE s'.id] at he'
        split at he'
        · rename_i heq
          rcases mem_append_singleton.mp he' with he' | rfl
          · exact hst.selectionRecorded s' hs' e' he'
          · rw [hunique s' hs' heq.symm, hsel, hticket]
        · rw [List.append_nil] at he'
          exact hst.selectionRecorded s' hs' e' he'
      armsWithPropensity := by
        intro id' e' he'
        rw [hE id'] at he'
        split at he'
        · rcases mem_append_singleton.mp he' with he' | rfl
          · exact hst.armsWithPropensity id' e' he'
          · rcases harm with ⟨h1, h2⟩ | ⟨ev, h1, h2⟩ <;> simp [h1, h2]
        · rw [List.append_nil] at he'
          exact hst.armsWithPropensity id' e' he'
      armsFromTickets := by
        intro id' e' he'
        rw [hE id'] at he'
        split at he'
        · rcases mem_append_singleton.mp he' with he' | rfl
          · exact hst.armsFromTickets id' e' he'
          · intro a p ha hp
            rcases harm with ⟨h1, _⟩ | ⟨ev, h1, h2⟩
            · rw [h1] at ha
              cases ha
            · rw [h1] at ha
              rw [h2] at hp
              cases ha
              cases hp
              rw [hticket]
        · rw [List.append_nil] at he'
          exact hst.armsFromTickets id' e' he'
      propensitiesOnGrid := by
        intro id' e' he' p hp
        rw [hE id'] at he'
        split at he'
        · rcases mem_append_singleton.mp he' with he' | rfl
          · exact hst.propensitiesOnGrid id' e' he' p hp
          · rcases harm with ⟨_, h2⟩ | ⟨ev, _, h2⟩
            · rw [h2] at hp
              cases hp
            · rw [h2] at hp
              cases hp
              exact propensity_grid _ _
        · rw [List.append_nil] at he'
          exact hst.propensitiesOnGrid id' e' he' p hp
      propensitiesRecorded := by
        intro s' hs' e' he' p hp
        rw [hStudies] at hs'
        rw [hE s'.id] at he'
        split at he'
        · rename_i heq
          rcases mem_append_singleton.mp he' with he' | rfl
          · exact hst.propensitiesRecorded s' hs' e' he' p hp
          · rw [hunique s' hs' heq.symm]
            rcases harm with ⟨_, h2⟩ | ⟨ev, _, h2⟩
            · rw [h2] at hp
              cases hp
            · rw [h2] at hp
              cases hp
              refine ⟨(propensity_pos_lt_one _ _).1, (propensity_pos_lt_one _ _).2, ?_, ?_⟩
              · intro f hf
                exact allocation_within_floor (hst.studiesValid s hsmem) hf ev
              · intro c hc
                simp only [propensity, allocationIndex, hc]
        · rw [List.append_nil] at he'
          exact hst.propensitiesRecorded s' hs' e' he' p hp
      scoresEnrolled := by
        intro id' r hr
        rw [hst'] at hr
        obtain ⟨e', he', h1, h2⟩ := hst.scoresEnrolled id' r hr
        exact ⟨e', by rw [hE id']; exact List.mem_append_left _ he', h1, h2⟩
      scoresDistinct := by rw [hst']; exact hst.scoresDistinct
      scoresBounded := by rw [hst']; exact hst.scoresBounded
      admissionsEnrolled := by
        intro id' a ha
        rw [hst'] at ha
        obtain ⟨e', he', h1, h2⟩ := hst.admissionsEnrolled id' a ha
        exact ⟨e', by rw [hE id']; exact List.mem_append_left _ he', h1, h2⟩
      admissionsDense := by rw [hst']; exact hst.admissionsDense
      admissionsDistinct := by rw [hst']; exact hst.admissionsDistinct
      admissionsScored := by
        intro s' hs' a ha
        rw [hst'] at hs' ha
        obtain ⟨e', he', h1, h2⟩ := hst.admissionsScored s' hs' a ha
        refine ⟨e', by rw [hE s'.id]; exact List.mem_append_left _ he', h1, ?_⟩
        rw [hst']
        exact h2
      exclusionsEnrolled := by
        intro id' x hx
        rcases hexcl with hex | ⟨rule, hex⟩
        · rw [hX0 hex id'] at hx
          obtain ⟨e', he', h1⟩ := hst.exclusionsEnrolled id' x hx
          exact ⟨e', by rw [hE id']; exact List.mem_append_left _ he', h1⟩
        · rw [hX1 rule hex id'] at hx
          split at hx
          · rename_i heq
            rcases mem_append_singleton.mp hx with hx | rfl
            · obtain ⟨e', he', h1⟩ := hst.exclusionsEnrolled id' x hx
              exact ⟨e', by rw [hE id']; exact List.mem_append_left _ he', h1⟩
            · refine ⟨e, ?_, hunit⟩
              rw [hE id', ite_eq_left heq]
              exact List.mem_append_right _ List.mem_cons_self
          · rw [List.append_nil] at hx
            obtain ⟨e', he', h1⟩ := hst.exclusionsEnrolled id' x hx
            exact ⟨e', by rw [hE id']; exact List.mem_append_left _ he', h1⟩
      exclusionsDistinct := by
        intro id'
        rcases hexcl with hex | ⟨rule, hex⟩
        · rw [hX0 hex id']
          exact hst.exclusionsDistinct id'
        · rw [hX1 rule hex id']
          split
          · rename_i heq
            subst heq
            refine nodup_map_append_singleton (hst.exclusionsDistinct id) ?_
            intro y hy
            obtain ⟨e', he', h1⟩ := hst.exclusionsEnrolled id y hy
            rw [← h1]
            exact hnotenr e' he'
          · rw [List.append_nil]
            exact hst.exclusionsDistinct id'
      admittedNotExcluded := by
        intro id' u hu hx
        rw [hst'] at hu
        rcases hexcl with hex | ⟨rule, hex⟩
        · rw [hX0 hex id'] at hx
          exact hst.admittedNotExcluded id' u hu hx
        · rw [hX1 rule hex id', List.map_append] at hx
          rcases List.mem_append.mp hx with hxl | hxr
          · exact hst.admittedNotExcluded id' u hu hxl
          · split at hxr
            · rename_i heq
              subst heq
              rw [List.map_cons, List.map_nil, List.mem_singleton] at hxr
              subst hxr
              obtain ⟨a, ha, hau⟩ := List.mem_map.mp hu
              obtain ⟨e', he', h1, _⟩ := hst.admissionsEnrolled id a ha
              exact hnotenr e' he' (h1.trans hau)
            · cases hxr
      evaluationsRegistered := by
        intro id' e' he'
        rw [hst'] at he' ⊢
        exact hst.evaluationsRegistered id' e' he'
      evaluationIdsDistinct := by rw [hst']; exact hst.evaluationIdsDistinct
      evaluationsDistinct := by rw [hst']; exact hst.evaluationsDistinct
      evaluationsPrefix := by
        intro s' hs' e' he'
        rw [hinputs s']
        rw [hst'] at hs' he'
        exact hst.evaluationsPrefix s' hs' e' he'
      evaluationsEvidence := by rw [hst']; exact hst.evaluationsEvidence
      evaluationsComponents := by
        intro s' hs' exponents hex e' he'
        rw [hinputs s']
        rw [hst'] at hs' he'
        exact hst.evaluationsComponents s' hs' exponents hex e' he'
      evaluationsRuntime := by rw [hst']; exact hst.evaluationsRuntime
      active := by rw [hst']; exact hst.active
      terminal := by rw [hst']; exact hst.terminal
      evaluationsVerdicts := by rw [hst']; exact hst.evaluationsVerdicts
      evaluationsDecided := by rw [hst']; exact hst.evaluationsDecided
      budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
      budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
      chargesRegistered := by rw [hst']; exact hst.chargesRegistered
      chargesDistinct := by rw [hst']; exact hst.chargesDistinct
      chargesAccounts := by rw [hst']; exact hst.chargesAccounts
      chargesBounded := by rw [hst']; exact hst.chargesBounded }

/-! ### Scores -/

/-- The store after a successful score. -/
private theorem score_ok {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {arm : Option Arm} {value : Rat} {st st' : Store}
    (h : st.score host id unit arm value = .ok st') :
    ∃ s r, st.study id = some s ∧ (∃ e, st.enrollment id unit = some e ∧ e.selected = true) ∧
      r.unit = unit ∧ r.arm = arm ∧ (∀ r' ∈ st.scores id unit, r'.arm ≠ arm) ∧
      (s.specification.design = .direct → 0 ≤ r.value) ∧
      (s.specification.design ≠ .direct → r.value = clip s.specification.bound r.value) ∧
      st' = { st with scoreRows := st.scoreRows ++ [(id, r)] } := by
  unfold Store.score at h
  split at h
  · cases h
  rename_i s hs
  split at h
  · cases h
  split at h
  · cases h
  rename_i e he
  split at h
  · cases h
  rename_i hsel
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hany
  have hnone : ∀ r' ∈ st.scores id unit, r'.arm ≠ arm := by
    intro r' hr' heq
    exact hany (List.any_eq_true.mpr ⟨r', hr', decide_eq_true heq⟩)
  split at h
  · rename_i hdirect
    split at h
    · cases h
    · rename_i hneg
      cases h
      exact ⟨s, ⟨unit, arm, value, false⟩, hs, ⟨e, he, hsel⟩, rfl, rfl, hnone,
        fun _ => Rat.not_lt.mp hneg, fun hne => absurd hdirect hne, rfl⟩
  · rename_i hnotdirect
    cases h
    exact ⟨s, ⟨unit, arm, clip s.specification.bound value, _⟩, hs, ⟨e, he, hsel⟩, rfl, rfl, hnone,
      fun hd => absurd hd hnotdirect, fun _ => (clip_clip _ _).symm, rfl⟩

/-- A score preserves the invariant. -/
private theorem step_score {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {arm : Option Arm} {value : Rat} {st st' : Store} (hst : st.Invariant)
    (h : st.score host id unit arm value = .ok st') : st'.Invariant := by
  obtain ⟨s, r, hs, ⟨e, he, hsel⟩, hunit, harm, hnone, hdirect, hclip, hst'⟩ := score_ok h
  obtain ⟨hsmem, hsid⟩ := Store.study_eq_some hs
  obtain ⟨hemem, heunit⟩ := Store.enrollment_eq_some he
  have hS : ∀ id', st'.studyScores id' = st.studyScores id' ++ (if id = id' then [r] else []) := by
    intro id'
    rw [hst']
    exact Store.rowsOf_append _ _ _
  have hSc : ∀ id' u, st'.scores id' u = st.scores id' u ++ (if id = id' ∧ r.unit = u then [r] else []) := by
    intro id' u
    rw [hst']
    exact scores_append st id r id' u
  have hunique : ∀ s' ∈ st.studies, s'.id = id → s' = s := fun s' hs' hid =>
    eq_of_nodup_map hst.studiesDistinct hs' hsmem (hid.trans hsid.symm)
  have hinputs : ∀ s' ∈ st.studies, inputs st' s' = inputs st s' := by
    intro s' hs'
    refine inputs_congr (by rw [hst']; rfl) (by intro a _; rw [hst']; rfl) ?_
    intro a ha e' he'
    obtain ⟨e'', he'', hunit'', hinput⟩ := hst.admissionsScored s' hs' a ha
    have hfound : st.enrollment s'.id a.unit = some e'' := by
      rw [← hunit'']
      exact hst.enrollment_of_mem he''
    rw [hfound] at he'
    cases he'
    rw [hSc s'.id a.unit]
    split
    · exact inputOf_append hinput r
    · rw [List.append_nil]
  exact
    { studiesDistinct := by rw [hst']; exact hst.studiesDistinct
      studiesValid := by rw [hst']; exact hst.studiesValid
      specificationDigests := by rw [hst']; exact hst.specificationDigests
      scoreDigests := by rw [hst']; exact hst.scoreDigests
      statusTerminal := by rw [hst']; exact hst.statusTerminal
      enrollmentsRegistered := by rw [hst']; exact hst.enrollmentsRegistered
      enrollmentsDense := by rw [hst']; exact hst.enrollmentsDense
      unitsDistinct := by rw [hst']; exact hst.unitsDistinct
      selectionRecorded := by rw [hst']; exact hst.selectionRecorded
      armsWithPropensity := by rw [hst']; exact hst.armsWithPropensity
      armsFromTickets := by rw [hst']; exact hst.armsFromTickets
      propensitiesOnGrid := by rw [hst']; exact hst.propensitiesOnGrid
      propensitiesRecorded := by rw [hst']; exact hst.propensitiesRecorded
      scoresEnrolled := by
        intro id' r' hr'
        rw [hS id'] at hr'
        rw [hst']
        split at hr'
        · rename_i heq
          rcases mem_append_singleton.mp hr' with hl | rfl
          · exact hst.scoresEnrolled id' r' hl
          · subst heq
            exact ⟨e, hemem, heunit.trans hunit.symm, hsel⟩
        · rw [List.append_nil] at hr'
          exact hst.scoresEnrolled id' r' hr'
      scoresDistinct := by
        intro id' u
        rw [hSc id' u]
        split
        · rename_i heq
          obtain ⟨rfl, hru⟩ := heq
          refine nodup_map_append_singleton (hst.scoresDistinct id u) ?_
          intro y hy
          rw [harm]
          rw [← hru, hunit] at hy
          exact hnone y hy
        · rw [List.append_nil]
          exact hst.scoresDistinct id' u
      scoresBounded := by
        intro s' hs' r' hr'
        rw [hst'] at hs'
        rw [hS s'.id] at hr'
        split at hr'
        · rename_i heq
          rcases mem_append_singleton.mp hr' with hl | rfl
          · exact hst.scoresBounded s' hs' r' hl
          · rw [hunique s' hs' heq.symm]
            exact ⟨hdirect, hclip⟩
        · rw [List.append_nil] at hr'
          exact hst.scoresBounded s' hs' r' hr'
      admissionsEnrolled := by rw [hst']; exact hst.admissionsEnrolled
      admissionsDense := by rw [hst']; exact hst.admissionsDense
      admissionsDistinct := by rw [hst']; exact hst.admissionsDistinct
      admissionsScored := by
        intro s' hs' a ha
        rw [hst'] at hs' ha
        obtain ⟨e', he', h1, h2⟩ := hst.admissionsScored s' hs' a ha
        refine ⟨e', by rw [hst']; exact he', h1, ?_⟩
        rw [hSc s'.id a.unit]
        split
        · rw [inputOf_append h2]
          exact h2
        · rw [List.append_nil]
          exact h2
      exclusionsEnrolled := by rw [hst']; exact hst.exclusionsEnrolled
      exclusionsDistinct := by rw [hst']; exact hst.exclusionsDistinct
      admittedNotExcluded := by rw [hst']; exact hst.admittedNotExcluded
      evaluationsRegistered := by rw [hst']; exact hst.evaluationsRegistered
      evaluationIdsDistinct := by rw [hst']; exact hst.evaluationIdsDistinct
      evaluationsDistinct := by rw [hst']; exact hst.evaluationsDistinct
      evaluationsPrefix := by
        intro s' hs' e' he'
        rw [hst'] at hs' he'
        rw [hinputs s' hs']
        exact hst.evaluationsPrefix s' hs' e' he'
      evaluationsEvidence := by rw [hst']; exact hst.evaluationsEvidence
      evaluationsComponents := by
        intro s' hs' exponents hex e' he'
        rw [hst'] at hs' he'
        rw [hinputs s' hs']
        exact hst.evaluationsComponents s' hs' exponents hex e' he'
      evaluationsRuntime := by rw [hst']; exact hst.evaluationsRuntime
      active := by rw [hst']; exact hst.active
      terminal := by rw [hst']; exact hst.terminal
      evaluationsVerdicts := by rw [hst']; exact hst.evaluationsVerdicts
      evaluationsDecided := by rw [hst']; exact hst.evaluationsDecided
      budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
      budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
      chargesRegistered := by rw [hst']; exact hst.chargesRegistered
      chargesDistinct := by rw [hst']; exact hst.chargesDistinct
      chargesAccounts := by rw [hst']; exact hst.chargesAccounts
      chargesBounded := by rw [hst']; exact hst.chargesBounded }

/-! ### Admissions -/

/-- The store after a successful admission: unchanged when the unit was
excluded, else with the exclusion the baseline-scope rule makes or with the
admission. -/
private theorem admit_ok {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {r : Option String} {st st' : Store} (h : st.admit host id unit = .ok (r, st')) :
    st' = st ∨
    ∃ s e, st.study id = some s ∧ st.enrollment id unit = some e ∧ e.selected = true ∧
      st.excluded id unit = none ∧ st.admitted id unit = false ∧
      ((∃ rule, st' = { st with exclusionRows := st.exclusionRows ++ [(id, ⟨unit, rule⟩)] }) ∨
       ((inputOf s.specification.design e (st.scores id unit)).isSome = true ∧
        st' = { st with
          admissionRows := st.admissionRows ++ [(id, ⟨(st.admissions id).length, unit⟩)] })) := by
  unfold Store.admit at h
  split at h
  · cases h
  rename_i s hs
  split at h
  · cases h
  split at h
  · cases h
  rename_i e he
  split at h
  · cases h
    exact Or.inl rfl
  rename_i hexcl
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i hsel
  split at h
  · cases h
  rename_i x hinput
  split at h
  · cases h
  · rename_i rule hrule
    cases h
    exact Or.inr ⟨s, e, hs, he, hsel, hexcl, by simpa using hadm, Or.inl ⟨rule, rfl⟩⟩
  · cases h
    exact Or.inr ⟨s, e, hs, he, hsel, hexcl, by simpa using hadm,
      Or.inr ⟨by rw [hinput]; rfl, rfl⟩⟩

/-- An exclusion at admission preserves the invariant. -/
private theorem step_admit_exclusion {id : StudyId} {unit : UnitId} {rule : String}
    {st st' : Store} (hst : st.Invariant) {e : Enrollment}
    (he : st.enrollment id unit = some e) (hexcl : st.excluded id unit = none)
    (hadm : st.admitted id unit = false)
    (hst' : st' = { st with exclusionRows := st.exclusionRows ++ [(id, ⟨unit, rule⟩)] }) :
    st'.Invariant := by
  obtain ⟨hemem, heunit⟩ := Store.enrollment_eq_some he
  have hnotexcl := Store.excluded_eq_none.mp hexcl
  have hnotadm := Store.admitted_eq_false.mp hadm
  have hX : ∀ id', st'.exclusions id' = st.exclusions id' ++ (if id = id' then [⟨unit, rule⟩] else []) := by
    intro id'
    rw [hst']
    exact Store.rowsOf_append _ _ _
  exact
    { studiesDistinct := by rw [hst']; exact hst.studiesDistinct
      studiesValid := by rw [hst']; exact hst.studiesValid
      specificationDigests := by rw [hst']; exact hst.specificationDigests
      scoreDigests := by rw [hst']; exact hst.scoreDigests
      statusTerminal := by rw [hst']; exact hst.statusTerminal
      enrollmentsRegistered := by rw [hst']; exact hst.enrollmentsRegistered
      enrollmentsDense := by rw [hst']; exact hst.enrollmentsDense
      unitsDistinct := by rw [hst']; exact hst.unitsDistinct
      selectionRecorded := by rw [hst']; exact hst.selectionRecorded
      armsWithPropensity := by rw [hst']; exact hst.armsWithPropensity
      armsFromTickets := by rw [hst']; exact hst.armsFromTickets
      propensitiesOnGrid := by rw [hst']; exact hst.propensitiesOnGrid
      propensitiesRecorded := by rw [hst']; exact hst.propensitiesRecorded
      scoresEnrolled := by rw [hst']; exact hst.scoresEnrolled
      scoresDistinct := by rw [hst']; exact hst.scoresDistinct
      scoresBounded := by rw [hst']; exact hst.scoresBounded
      admissionsEnrolled := by rw [hst']; exact hst.admissionsEnrolled
      admissionsDense := by rw [hst']; exact hst.admissionsDense
      admissionsDistinct := by rw [hst']; exact hst.admissionsDistinct
      admissionsScored := by rw [hst']; exact hst.admissionsScored
      exclusionsEnrolled := by
        intro id' x hx
        rw [hX id'] at hx
        rw [hst']
        split at hx
        · rename_i heq
          rcases mem_append_singleton.mp hx with hl | rfl
          · exact hst.exclusionsEnrolled id' x hl
          · subst heq
            exact ⟨e, hemem, heunit⟩
        · rw [List.append_nil] at hx
          exact hst.exclusionsEnrolled id' x hx
      exclusionsDistinct := by
        intro id'
        rw [hX id']
        split
        · rename_i heq
          subst heq
          exact nodup_map_append_singleton (hst.exclusionsDistinct id) fun y hy => hnotexcl y hy
        · rw [List.append_nil]
          exact hst.exclusionsDistinct id'
      admittedNotExcluded := by
        intro id' u hu hx
        rw [hst'] at hu
        rw [hX id', List.map_append] at hx
        rcases List.mem_append.mp hx with hxl | hxr
        · exact hst.admittedNotExcluded id' u hu hxl
        · split at hxr
          · rename_i heq
            subst heq
            rw [List.map_cons, List.map_nil, List.mem_singleton] at hxr
            subst hxr
            obtain ⟨a, ha, hau⟩ := List.mem_map.mp hu
            exact hnotadm a ha hau
          · cases hxr
      evaluationsRegistered := by rw [hst']; exact hst.evaluationsRegistered
      evaluationIdsDistinct := by rw [hst']; exact hst.evaluationIdsDistinct
      evaluationsDistinct := by rw [hst']; exact hst.evaluationsDistinct
      evaluationsPrefix := by rw [hst']; exact hst.evaluationsPrefix
      evaluationsEvidence := by rw [hst']; exact hst.evaluationsEvidence
      evaluationsComponents := by rw [hst']; exact hst.evaluationsComponents
      evaluationsRuntime := by rw [hst']; exact hst.evaluationsRuntime
      active := by rw [hst']; exact hst.active
      terminal := by rw [hst']; exact hst.terminal
      evaluationsVerdicts := by rw [hst']; exact hst.evaluationsVerdicts
      evaluationsDecided := by rw [hst']; exact hst.evaluationsDecided
      budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
      budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
      chargesRegistered := by rw [hst']; exact hst.chargesRegistered
      chargesDistinct := by rw [hst']; exact hst.chargesDistinct
      chargesAccounts := by rw [hst']; exact hst.chargesAccounts
      chargesBounded := by rw [hst']; exact hst.chargesBounded }

/-- An admission preserves the invariant. -/
private theorem step_admit_admission {id : StudyId} {unit : UnitId} {st st' : Store}
    (hst : st.Invariant) {s : Study} {e : Enrollment} (hs : st.study id = some s)
    (he : st.enrollment id unit = some e) (hsel : e.selected = true)
    (hexcl : st.excluded id unit = none) (hadm : st.admitted id unit = false)
    (hinput : (inputOf s.specification.design e (st.scores id unit)).isSome = true)
    (hst' : st' = { st with
      admissionRows := st.admissionRows ++ [(id, ⟨(st.admissions id).length, unit⟩)] }) :
    st'.Invariant := by
  obtain ⟨hsmem, hsid⟩ := Store.study_eq_some hs
  obtain ⟨hemem, heunit⟩ := Store.enrollment_eq_some he
  have hnotexcl := Store.excluded_eq_none.mp hexcl
  have hnotadm := Store.admitted_eq_false.mp hadm
  have hunique : ∀ s' ∈ st.studies, s'.id = id → s' = s := fun s' hs' hid =>
    eq_of_nodup_map hst.studiesDistinct hs' hsmem (hid.trans hsid.symm)
  have hA : ∀ id', st'.admissions id' =
      st.admissions id' ++ (if id = id' then [⟨(st.admissions id).length, unit⟩] else []) := by
    intro id'
    rw [hst']
    exact Store.rowsOf_append _ _ _
  have hAP : ∀ id', acceptedPrefix (st'.admissions id') =
      acceptedPrefix (st.admissions id') ++
        (if id = id' then [⟨(st.admissions id).length, unit⟩] else []) := by
    intro id'
    rw [hA id']
    split
    · rename_i heq
      subst heq
      exact acceptedPrefix_append _ _ fun b hb => Nat.le_of_lt (position_lt_of_dense hst hb)
    · rw [List.append_nil, List.append_nil]
  have hinputs : ∀ s', ∃ rest, inputs st' s' = inputs st s' ++ rest := by
    intro s'
    unfold inputs
    rw [hAP s'.id, List.filterMap_append, hst']
    exact ⟨_, rfl⟩
  exact
    { studiesDistinct := by rw [hst']; exact hst.studiesDistinct
      studiesValid := by rw [hst']; exact hst.studiesValid
      specificationDigests := by rw [hst']; exact hst.specificationDigests
      scoreDigests := by rw [hst']; exact hst.scoreDigests
      statusTerminal := by rw [hst']; exact hst.statusTerminal
      enrollmentsRegistered := by rw [hst']; exact hst.enrollmentsRegistered
      enrollmentsDense := by rw [hst']; exact hst.enrollmentsDense
      unitsDistinct := by rw [hst']; exact hst.unitsDistinct
      selectionRecorded := by rw [hst']; exact hst.selectionRecorded
      armsWithPropensity := by rw [hst']; exact hst.armsWithPropensity
      armsFromTickets := by rw [hst']; exact hst.armsFromTickets
      propensitiesOnGrid := by rw [hst']; exact hst.propensitiesOnGrid
      propensitiesRecorded := by rw [hst']; exact hst.propensitiesRecorded
      scoresEnrolled := by rw [hst']; exact hst.scoresEnrolled
      scoresDistinct := by rw [hst']; exact hst.scoresDistinct
      scoresBounded := by rw [hst']; exact hst.scoresBounded
      admissionsEnrolled := by
        intro id' a ha
        rw [hA id'] at ha
        rw [hst']
        split at ha
        · rename_i heq
          rcases mem_append_singleton.mp ha with hl | rfl
          · exact hst.admissionsEnrolled id' a hl
          · subst heq
            exact ⟨e, hemem, heunit, hsel⟩
        · rw [List.append_nil] at ha
          exact hst.admissionsEnrolled id' a ha
      admissionsDense := by
        intro id'
        rw [hAP id', hA id']
        split
        · rename_i heq
          subst heq
          rw [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil, hst.admissionsDense id, List.range_succ]
        · rw [List.append_nil, List.append_nil]
          exact hst.admissionsDense id'
      admissionsDistinct := by
        intro id'
        rw [hA id']
        split
        · rename_i heq
          subst heq
          exact nodup_map_append_singleton (hst.admissionsDistinct id) fun y hy => hnotadm y hy
        · rw [List.append_nil]
          exact hst.admissionsDistinct id'
      admissionsScored := by
        intro s' hs' a ha
        rw [hst'] at hs'
        rw [hA s'.id] at ha
        split at ha
        · rename_i heq
          rcases mem_append_singleton.mp ha with hl | rfl
          · obtain ⟨e', he', h1, h2⟩ := hst.admissionsScored s' hs' a hl
            exact ⟨e', by rw [hst']; exact he', h1, by rw [hst']; exact h2⟩
          · rw [hunique s' hs' heq.symm]
            refine ⟨e, by rw [hst', hsid]; exact hemem, heunit, ?_⟩
            rw [hst', hsid]
            exact hinput
        · rw [List.append_nil] at ha
          obtain ⟨e', he', h1, h2⟩ := hst.admissionsScored s' hs' a ha
          exact ⟨e', by rw [hst']; exact he', h1, by rw [hst']; exact h2⟩
      exclusionsEnrolled := by rw [hst']; exact hst.exclusionsEnrolled
      exclusionsDistinct := by rw [hst']; exact hst.exclusionsDistinct
      admittedNotExcluded := by
        intro id' u hu hx
        rw [hst'] at hx
        rw [hA id', List.map_append] at hu
        rcases List.mem_append.mp hu with hul | hur
        · exact hst.admittedNotExcluded id' u hul hx
        · split at hur
          · rename_i heq
            subst heq
            rw [List.map_cons, List.map_nil, List.mem_singleton] at hur
            subst hur
            obtain ⟨x, hx', hxu⟩ := List.mem_map.mp hx
            exact hnotexcl x hx' hxu
          · cases hur
      evaluationsRegistered := by rw [hst']; exact hst.evaluationsRegistered
      evaluationIdsDistinct := by rw [hst']; exact hst.evaluationIdsDistinct
      evaluationsDistinct := by rw [hst']; exact hst.evaluationsDistinct
      evaluationsPrefix := by
        intro s' hs' e' he'
        rw [hst'] at hs' he'
        obtain ⟨rest, hrest⟩ := hinputs s'
        rw [hrest]
        obtain ⟨h1, h2⟩ := hst.evaluationsPrefix s' hs' e' he'
        refine ⟨?_, ?_⟩
        · rw [List.length_append]
          exact Nat.le_trans h1 (Nat.le_add_right _ _)
        · rw [List.take_append_of_le_length h1]
          exact h2
      evaluationsEvidence := by rw [hst']; exact hst.evaluationsEvidence
      evaluationsComponents := by
        intro s' hs' exponents hex e' he'
        rw [hst'] at hs' he'
        obtain ⟨rest, hrest⟩ := hinputs s'
        rw [hrest]
        obtain ⟨h1, _⟩ := hst.evaluationsPrefix s' hs' e' he'
        rw [List.take_append_of_le_length h1]
        exact hst.evaluationsComponents s' hs' exponents hex e' he'
      evaluationsRuntime := by rw [hst']; exact hst.evaluationsRuntime
      active := by rw [hst']; exact hst.active
      terminal := by rw [hst']; exact hst.terminal
      evaluationsVerdicts := by rw [hst']; exact hst.evaluationsVerdicts
      evaluationsDecided := by rw [hst']; exact hst.evaluationsDecided
      budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
      budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
      chargesRegistered := by rw [hst']; exact hst.chargesRegistered
      chargesDistinct := by rw [hst']; exact hst.chargesDistinct
      chargesAccounts := by rw [hst']; exact hst.chargesAccounts
      chargesBounded := by rw [hst']; exact hst.chargesBounded }

/-- Admission preserves the invariant. -/
private theorem step_admit {Outcome : Type} {host : Host Outcome} {id : StudyId} {unit : UnitId}
    {r : Option String} {st st' : Store} (hst : st.Invariant)
    (h : st.admit host id unit = .ok (r, st')) : st'.Invariant := by
  rcases admit_ok h with rfl | ⟨s, e, hs, he, hsel, hexcl, hadm, ⟨rule, hst'⟩ | ⟨hinput, hst'⟩⟩
  · exact hst
  · exact step_admit_exclusion hst he hexcl hadm hst'
  · exact step_admit_admission hst hs he hsel hexcl hadm hinput hst'

/-! ### Evaluations -/

/-- The store after a successful evaluation. -/
private theorem evaluate_ok {Outcome : Type} {host : Host Outcome} {id : StudyId}
    {verdicts : List Verdict} {evalId : EvaluationId} {ev : Evaluation} {st st' : Store}
    (h : st.evaluate host id verdicts evalId = .ok (ev, st')) :
    ∃ s rules, st.study id = some s ∧ host.rules? s.specification = some rules ∧
      verdictsMatch s.specification.conditions verdicts = true ∧ st.evaluation evalId = none ∧
      (∀ e ∈ st.evaluations id, e.prefixLength ≠ (inputs st s).length) ∧
      ev = ⟨evalId, (inputs st s).length, digest (inputs st s), (prefixWealth st s rules).2,
        evidenceOf (prefixWealth st s rules).2, verdicts,
        Store.decisionOf st s (inputs st s).length (evidenceOf (prefixWealth st s rules).2) verdicts,
        runtimeDigest⟩ ∧
      ((¬ (s.terminalEvaluation = none ∧ ev.decision ≠ .continue) ∧
          st' = { st with evaluationRows := st.evaluationRows ++ [(id, ev)] }) ∨
       ((s.terminalEvaluation = none ∧ ev.decision ≠ .continue) ∧
          st' = Store.markTerminal { st with evaluationRows := st.evaluationRows ++ [(id, ev)] }
            id evalId)) := by
  unfold Store.evaluate at h
  split at h
  · cases h
  rename_i s hs
  split at h
  · cases h
  rename_i rules hrules
  split at h
  · cases h
  rename_i hmatched
  have hmatched' : verdictsMatch s.specification.conditions verdicts = true := by
    simpa using hmatched
  split at h
  · cases h
  rename_i hnone
  dsimp only at h
  split at h
  · cases h
  rename_i hfresh
  have hfresh' : ∀ e ∈ st.evaluations id, e.prefixLength ≠ (inputs st s).length :=
    fun e he heq => hfresh (List.any_eq_true.mpr ⟨e, he, decide_eq_true heq⟩)
  have hwealth : s.specification.wealthFrom rules (st.latestEvaluation s.id) (inputs st s) =
      (prefixWealth st s rules).2 := Host.wealthFrom_eq hrules _ _
  rw [hwealth] at h
  split at h
  · rename_i hterm
    cases h
    exact ⟨s, rules, hs, hrules, hmatched', Option.not_isSome_iff_eq_none.mp hnone, hfresh', rfl,
      Or.inr ⟨hterm, rfl⟩⟩
  · rename_i hterm
    cases h
    exact ⟨s, rules, hs, hrules, hmatched', Option.not_isSome_iff_eq_none.mp hnone, hfresh', rfl,
      Or.inl ⟨hterm, rfl⟩⟩

/-- Evaluation preserves the invariant. -/
private theorem step_evaluate {Outcome : Type} {host : Host Outcome} {id : StudyId}
    {verdicts : List Verdict} {evalId : EvaluationId} {ev : Evaluation} {st st' : Store}
    (hst : st.Invariant) (h : st.evaluate host id verdicts evalId = .ok (ev, st')) :
    st'.Invariant := by
  obtain ⟨s, rules, hs, hrules, hmatched, hnone, hfresh, hev, hcase⟩ := evaluate_ok h
  obtain ⟨hsmem, hsid⟩ := Store.study_eq_some hs
  have hunique : ∀ s' ∈ st.studies, s'.id = id → s' = s := fun s' hs' hid =>
    eq_of_nodup_map hst.studiesDistinct hs' hsmem (hid.trans hsid.symm)
  have hnoid := Store.evaluation_eq_none.mp hnone
  have hevid : ev.id = evalId := by rw [hev]
  have hlen : ev.prefixLength = (inputs st s).length := by rw [hev]
  have hdig : ev.prefixDigest = digest (inputs st s) := by rw [hev]
  have hcomp : ev.components = (prefixWealth st s rules).2 := by rw [hev]
  have hevi : ev.evidence = evidenceOf ev.components := by rw [hev]
  have hrt : ev.runtimeDigest = runtimeDigest := by rw [hev]
  have hdec : ev.decision =
      Store.decisionOf st s (inputs st s).length (evidenceOf (prefixWealth st s rules).2) verdicts := by
    rw [hev]
  have hcomps : ∀ exponents, s.specification.stakes = .constantGrid exponents →
      ev.components = s.specification.evaluate s.specification.stakes.rules (inputs st s) := by
    intro exponents hex
    have hr : rules = s.specification.stakes.rules := by
      unfold Host.rules? at hrules
      rw [hex] at hrules ⊢
      exact (Option.some.inj hrules).symm
    rw [hcomp, hr]
    exact prefixWealth_eq_evaluate hst hsmem hex
  have hdecActive : s.terminalEvaluation = none →
      ev.decision = s.specification.decide ev.prefixLength ev.evidence ev.verdicts := by
    intro hn
    rw [hev]
    show Store.decisionOf st s _ _ _ = _
    unfold Store.decisionOf
    rw [hn]
    rfl
  have hdecTerm : ∀ tid, s.terminalEvaluation = some tid →
      ∃ t ∈ st.evaluations s.id, t.id = tid ∧ t.decision ≠ .continue ∧
        (∀ e ∈ st.evaluations s.id, (e.prefixLength < t.prefixLength → e.decision = .continue) ∧
          (t.prefixLength ≤ e.prefixLength → e.decision = t.decision)) ∧
        ev.decision = t.decision := by
    intro tid htid
    obtain ⟨t, ht, htid', hne, hall⟩ := hst.terminal s hsmem tid htid
    refine ⟨t, ht, htid', hne, hall, ?_⟩
    rw [hdec]
    unfold Store.decisionOf
    rw [htid, Option.bind_some, ← htid', hst.evaluation_of_mem ht]
  have hidsDistinct : ((st.evaluationRows ++ [(id, ev)]).map fun r => r.2.id).Nodup := by
    refine nodup_map_append_singleton hst.evaluationIdsDistinct ?_
    intro r hr heq
    exact hnoid r.1 r.2 hr (heq.trans hevid)
  have hdistinct : ∀ id', ((st.evaluations id' ++ (if id = id' then [ev] else [])).map
      Evaluation.prefixLength).Nodup := by
    intro id'
    split
    · rename_i hid
      subst id'
      exact nodup_map_append_singleton (hst.evaluationsDistinct id) fun e he heq =>
        hfresh e he (heq.trans hlen)
    · rw [List.append_nil]
      exact hst.evaluationsDistinct id'
  have hnewPrefix : ev.prefixLength ≤ (inputs st s).length ∧
      ev.prefixDigest = digest ((inputs st s).take ev.prefixLength) := by
    rw [hlen, List.take_length]
    exact ⟨Nat.le_refl _, hdig⟩
  have hvers : ∀ a ∈ st.studies,
      ∀ e ∈ st.evaluations a.id ++ (if id = a.id then [ev] else []),
        verdictsMatch a.specification.conditions e.verdicts = true := by
    intro a ha e he
    split at he
    · rename_i hid
      rcases mem_append_singleton.mp he with he | rfl
      · exact hst.evaluationsVerdicts a ha e he
      · rw [hunique a ha hid.symm, hev]
        exact hmatched
    · rw [List.append_nil] at he
      exact hst.evaluationsVerdicts a ha e he
  rcases hcase with ⟨hA, hst'⟩ | ⟨hB, hst'⟩
  · -- no terminal decision on an active study: the study rows are unchanged
    have hV : ∀ id', st'.evaluations id' = st.evaluations id' ++ (if id = id' then [ev] else []) := by
      intro id'
      rw [hst']
      exact Store.rowsOf_append _ _ _
    have hinputs : ∀ s', inputs st' s' = inputs st s' := by
      intro s'
      rw [hst']
      rfl
    have hcont : s.terminalEvaluation = none → ev.decision = .continue := fun hnone' =>
      Decidable.byContradiction fun hne => hA ⟨hnone', hne⟩
    exact
      { studiesDistinct := by rw [hst']; exact hst.studiesDistinct
        studiesValid := by rw [hst']; exact hst.studiesValid
        specificationDigests := by rw [hst']; exact hst.specificationDigests
        scoreDigests := by rw [hst']; exact hst.scoreDigests
        statusTerminal := by rw [hst']; exact hst.statusTerminal
        enrollmentsRegistered := by rw [hst']; exact hst.enrollmentsRegistered
        enrollmentsDense := by rw [hst']; exact hst.enrollmentsDense
        unitsDistinct := by rw [hst']; exact hst.unitsDistinct
        selectionRecorded := by rw [hst']; exact hst.selectionRecorded
        armsWithPropensity := by rw [hst']; exact hst.armsWithPropensity
        armsFromTickets := by rw [hst']; exact hst.armsFromTickets
        propensitiesOnGrid := by rw [hst']; exact hst.propensitiesOnGrid
        propensitiesRecorded := by rw [hst']; exact hst.propensitiesRecorded
        scoresEnrolled := by rw [hst']; exact hst.scoresEnrolled
        scoresDistinct := by rw [hst']; exact hst.scoresDistinct
        scoresBounded := by rw [hst']; exact hst.scoresBounded
        admissionsEnrolled := by rw [hst']; exact hst.admissionsEnrolled
        admissionsDense := by rw [hst']; exact hst.admissionsDense
        admissionsDistinct := by rw [hst']; exact hst.admissionsDistinct
        admissionsScored := by rw [hst']; exact hst.admissionsScored
        exclusionsEnrolled := by rw [hst']; exact hst.exclusionsEnrolled
        exclusionsDistinct := by rw [hst']; exact hst.exclusionsDistinct
        admittedNotExcluded := by rw [hst']; exact hst.admittedNotExcluded
        evaluationsRegistered := by
          intro id' e' he'
          rw [hst'] at he' ⊢
          rcases mem_append_singleton.mp he' with hl | hr
          · exact hst.evaluationsRegistered id' e' hl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
            exact ⟨s, hsmem, hsid⟩
        evaluationIdsDistinct := by rw [hst']; exact hidsDistinct
        evaluationsDistinct := by
          intro id'
          rw [hV id']
          exact hdistinct id'
        evaluationsPrefix := by
          intro s' hs' e' he'
          rw [hinputs s']
          rw [hst'] at hs'
          rw [hV s'.id] at he'
          by_cases hid : id = s'.id
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsPrefix s' hs' e' hl
            · rw [hunique s' hs' hid.symm]
              exact hnewPrefix
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsPrefix s' hs' e' he'
        evaluationsEvidence := by
          intro id' e' he'
          rw [hV id'] at he'
          by_cases hid : id = id'
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsEvidence id' e' hl
            · exact hevi
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsEvidence id' e' he'
        evaluationsComponents := by
          intro s' hs' exponents hex e' he'
          rw [hinputs s']
          rw [hst'] at hs'
          rw [hV s'.id] at he'
          by_cases hid : id = s'.id
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsComponents s' hs' exponents hex e' hl
            · have hss : s' = s := hunique s' hs' hid.symm
              subst hss
              rw [hlen, List.take_length]
              exact hcomps exponents hex
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsComponents s' hs' exponents hex e' he'
        evaluationsRuntime := by
          intro id' e' he'
          rw [hV id'] at he'
          by_cases hid : id = id'
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsRuntime id' e' hl
            · exact hrt
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsRuntime id' e' he'
        active := by
          intro s' hs' hnone' e' he'
          rw [hst'] at hs'
          rw [hV s'.id] at he'
          by_cases hid : id = s'.id
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.active s' hs' hnone' e' hl
            · have hss : s' = s := hunique s' hs' hid.symm
              subst hss
              exact hcont hnone'
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.active s' hs' hnone' e' he'
        terminal := by
          intro s' hs' tid htid
          rw [hst'] at hs'
          by_cases hid : id = s'.id
          · have hss : s' = s := hunique s' hs' hid.symm
            subst hss
            obtain ⟨t, ht, h1, h2, hall, hevdec⟩ := hdecTerm tid htid
            refine ⟨t, by rw [hV, ite_eq_left hid]; exact List.mem_append_left _ ht, h1, h2, ?_⟩
            intro e' he'
            rw [hV, ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hall e' hl
            · obtain ⟨hle, _⟩ := hst.evaluationsPrefix s' hsmem t ht
              rw [hlen]
              exact ⟨fun hlt => absurd hlt (Nat.not_lt.mpr hle), fun _ => hevdec⟩
          · obtain ⟨t, ht, h1, h2, hall⟩ := hst.terminal s' hs' tid htid
            refine ⟨t, by rw [hV, ite_eq_right hid, List.append_nil]; exact ht, h1, h2, ?_⟩
            intro e' he'
            rw [hV, ite_eq_right hid, List.append_nil] at he'
            exact hall e' he'
        evaluationsVerdicts := by
          intro a ha
          rw [hst'] at ha
          rw [hV]
          exact hvers a ha
        evaluationsDecided := by
          intro a ha
          rw [hst'] at ha
          have hold := hst.evaluationsDecided a ha
          rw [hV]
          by_cases hid : id = a.id
          · rw [ite_eq_left hid]
            have has : a = s := hunique a ha hid.symm
            subst a
            cases hptr : s.terminalEvaluation with
            | none =>
              rw [hptr] at hold
              intro r hr
              rcases mem_append_singleton.mp hr with hr | rfl
              · exact hold r hr
              · exact hdecActive hptr
            | some tid =>
              rw [hptr] at hold
              obtain ⟨t, ht, htid, hne, hall⟩ := hold
              refine ⟨t, List.mem_append_left _ ht, htid, hne, ?_⟩
              intro r hr hle
              rcases mem_append_singleton.mp hr with hr | rfl
              · exact hall r hr hle
              · have htlen := (hst.evaluationsPrefix s hsmem t ht).1
                have htne := hfresh t (hsid ▸ ht)
                omega
          · rw [ite_eq_right hid, List.append_nil]
            exact hold
        budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
        budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
        chargesRegistered := by rw [hst']; exact hst.chargesRegistered
        chargesDistinct := by rw [hst']; exact hst.chargesDistinct
        chargesAccounts := by rw [hst']; exact hst.chargesAccounts
        chargesBounded := by rw [hst']; exact hst.chargesBounded }
  · -- a terminal decision on an active study: the study row is marked terminal
    have hV : ∀ id', st'.evaluations id' = st.evaluations id' ++ (if id = id' then [ev] else []) := by
      intro id'
      rw [hst']
      exact Store.rowsOf_append _ _ _
    have hmem : ∀ s'', s'' ∈ st'.studies ↔ ∃ a ∈ st.studies,
        (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
          else a) = s'' := by
      intro s''
      rw [hst']
      simp only [Store.markTerminal, List.mem_map]
    have hinputs : ∀ a : Study, inputs st'
        (if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
          else a) = inputs st a := by
      intro a
      rw [hst']
      by_cases hid : a.id = id
      · rw [ite_eq_left hid]
        rfl
      · rw [ite_eq_right hid]
        rfl
    exact
      { studiesDistinct := by
          simp only [hst', Store.markTerminal, List.map_map, Function.comp_def, markTerminal_id]
          exact hst.studiesDistinct
        studiesValid := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_specification]
          exact hst.studiesValid a ha
        specificationDigests := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_specification, markTerminal_specificationDigest]
          exact hst.specificationDigests a ha
        scoreDigests := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_specification, markTerminal_scoreDigest]
          exact hst.scoreDigests a ha
        statusTerminal := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          by_cases hid : a.id = id
          · rw [ite_eq_left hid]
            exact ⟨fun _ => rfl, fun _ => rfl⟩
          · rw [ite_eq_right hid]
            exact hst.statusTerminal a ha
        enrollmentsRegistered := by
          intro id' e' he'
          rw [hst'] at he'
          obtain ⟨a, ha, hid⟩ := hst.enrollmentsRegistered id' e' he'
          exact ⟨_, (hmem _).mpr ⟨a, ha, rfl⟩, (markTerminal_id id evalId a).trans hid⟩
        enrollmentsDense := by rw [hst']; exact hst.enrollmentsDense
        unitsDistinct := by rw [hst']; exact hst.unitsDistinct
        selectionRecorded := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_id, markTerminal_specification, hst']
          exact hst.selectionRecorded a ha
        armsWithPropensity := by rw [hst']; exact hst.armsWithPropensity
        armsFromTickets := by rw [hst']; exact hst.armsFromTickets
        propensitiesOnGrid := by rw [hst']; exact hst.propensitiesOnGrid
        propensitiesRecorded := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_id, markTerminal_specification, hst']
          exact hst.propensitiesRecorded a ha
        scoresEnrolled := by rw [hst']; exact hst.scoresEnrolled
        scoresDistinct := by rw [hst']; exact hst.scoresDistinct
        scoresBounded := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_id, markTerminal_specification, hst']
          exact hst.scoresBounded a ha
        admissionsEnrolled := by rw [hst']; exact hst.admissionsEnrolled
        admissionsDense := by rw [hst']; exact hst.admissionsDense
        admissionsDistinct := by rw [hst']; exact hst.admissionsDistinct
        admissionsScored := by
          intro s'' hs''
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [markTerminal_id, markTerminal_specification, hst']
          exact hst.admissionsScored a ha
        exclusionsEnrolled := by rw [hst']; exact hst.exclusionsEnrolled
        exclusionsDistinct := by rw [hst']; exact hst.exclusionsDistinct
        admittedNotExcluded := by rw [hst']; exact hst.admittedNotExcluded
        evaluationsRegistered := by
          intro id' e' he'
          rw [hst'] at he'
          rcases mem_append_singleton.mp he' with hl | hr
          · obtain ⟨a, ha, hid⟩ := hst.evaluationsRegistered id' e' hl
            exact ⟨_, (hmem _).mpr ⟨a, ha, rfl⟩, (markTerminal_id id evalId a).trans hid⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
            exact ⟨_, (hmem _).mpr ⟨s, hsmem, rfl⟩, (markTerminal_id id' evalId s).trans hsid⟩
        evaluationIdsDistinct := by rw [hst']; exact hidsDistinct
        evaluationsDistinct := by
          intro id'
          rw [hV id']
          exact hdistinct id'
        evaluationsPrefix := by
          intro s'' hs'' e' he'
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [hinputs a]
          rw [markTerminal_id] at he'
          rw [hV a.id] at he'
          by_cases hid : id = a.id
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsPrefix a ha e' hl
            · rw [hunique a ha hid.symm]
              exact hnewPrefix
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsPrefix a ha e' he'
        evaluationsEvidence := by
          intro id' e' he'
          rw [hV id'] at he'
          by_cases hid : id = id'
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsEvidence id' e' hl
            · exact hevi
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsEvidence id' e' he'
        evaluationsComponents := by
          intro s'' hs'' exponents hex e' he'
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          rw [hinputs a]
          rw [markTerminal_id] at he'
          rw [markTerminal_specification] at hex ⊢
          rw [hV a.id] at he'
          by_cases hid : id = a.id
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsComponents a ha exponents hex e' hl
            · have has : a = s := hunique a ha hid.symm
              subst has
              rw [hlen, List.take_length]
              exact hcomps exponents hex
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsComponents a ha exponents hex e' he'
        evaluationsRuntime := by
          intro id' e' he'
          rw [hV id'] at he'
          by_cases hid : id = id'
          · rw [ite_eq_left hid] at he'
            rcases mem_append_singleton.mp he' with hl | rfl
            · exact hst.evaluationsRuntime id' e' hl
            · exact hrt
          · rw [ite_eq_right hid, List.append_nil] at he'
            exact hst.evaluationsRuntime id' e' he'
        active := by
          intro s'' hs'' hnone' e' he'
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          by_cases hid : a.id = id
          · rw [ite_eq_left hid] at hnone'
            cases hnone'
          · rw [ite_eq_right hid] at hnone' he'
            rw [hV a.id, ite_eq_right (fun h => hid h.symm), List.append_nil] at he'
            exact hst.active a ha hnone' e' he'
        terminal := by
          intro s'' hs'' tid htid
          obtain ⟨a, ha, rfl⟩ := (hmem s'').mp hs''
          by_cases hid : a.id = id
          · rw [ite_eq_left hid] at htid ⊢
            have htid' : tid = evalId := (Option.some.inj htid).symm
            subst htid'
            have has : a = s := hunique a ha hid
            subst has
            refine ⟨ev, ?_, hevid, hB.2, ?_⟩
            · show ev ∈ st'.evaluations a.id
              rw [hV, ite_eq_left hid.symm]
              exact List.mem_append_right _ List.mem_cons_self
            · intro e' he'
              have he'' : e' ∈ st'.evaluations a.id := he'
              rw [hV, ite_eq_left hid.symm] at he''
              rcases mem_append_singleton.mp he'' with hl | rfl
              · have hc := hst.active a hsmem hB.1 e' hl
                obtain ⟨hle, _⟩ := hst.evaluationsPrefix a hsmem e' hl
                have hlt : e'.prefixLength < ev.prefixLength := by
                  rw [hlen]
                  exact Nat.lt_of_le_of_ne hle (hfresh e' (hid ▸ hl))
                exact ⟨fun _ => hc, fun hge => absurd hge (Nat.not_le.mpr hlt)⟩
              · exact ⟨fun hlt => absurd hlt (Nat.lt_irrefl _), fun _ => rfl⟩
          · rw [ite_eq_right hid] at htid ⊢
            obtain ⟨t, ht, h1, h2, hall⟩ := hst.terminal a ha tid htid
            have hne : id ≠ a.id := fun h => hid h.symm
            refine ⟨t, by rw [hV, ite_eq_right hne, List.append_nil]; exact ht, h1, h2, ?_⟩
            intro e' he'
            rw [hV, ite_eq_right hne, List.append_nil] at he'
            exact hall e' he'
        evaluationsVerdicts := by
          intro s' hs' e he
          obtain ⟨a, ha, rfl⟩ := (hmem _).mp hs'
          rw [markTerminal_id, hV] at he
          rw [markTerminal_specification]
          exact hvers a ha e he
        evaluationsDecided := by
          intro s' hs'
          obtain ⟨a, ha, rfl⟩ := (hmem _).mp hs'
          by_cases hid : a.id = id
          · rw [ite_eq_left hid]
            have has : a = s := hunique a ha hid
            subst a
            change ∃ t ∈ st'.evaluations s.id, t.id = evalId ∧ t.decision ≠ .continue ∧
              ∀ r ∈ st'.evaluations s.id, r.prefixLength ≤ t.prefixLength →
                r.decision = s.specification.decide r.prefixLength r.evidence r.verdicts
            rw [hV, ite_eq_left hid.symm]
            refine ⟨ev, List.mem_append_right _ List.mem_cons_self, hevid, hB.2, ?_⟩
            have hold := hst.evaluationsDecided s hsmem
            rw [hB.1] at hold
            intro r hr _
            rcases mem_append_singleton.mp hr with hr | rfl
            · exact hold r hr
            · exact hdecActive hB.1
          · rw [ite_eq_right hid, hV, ite_eq_right (Ne.symm hid), List.append_nil]
            exact hst.evaluationsDecided a ha
        budgetsDistinct := by rw [hst']; exact hst.budgetsDistinct
        budgetsNonneg := by rw [hst']; exact hst.budgetsNonneg
        chargesRegistered := by
          intro c hc
          rw [hst'] at hc
          obtain ⟨a, ha, h1, h2, h3⟩ := hst.chargesRegistered c hc
          refine ⟨_, (hmem _).mpr ⟨a, ha, rfl⟩, (markTerminal_id id evalId a).trans h1, ?_, ?_⟩
          · rw [markTerminal_specification]
            exact h2
          · rw [markTerminal_specification]
            exact h3
        chargesDistinct := by rw [hst']; exact hst.chargesDistinct
        chargesAccounts := by rw [hst']; exact hst.chargesAccounts
        chargesBounded := by rw [hst']; exact hst.chargesBounded }

/-! ### The named theorems -/

/-- Every store-changing operation preserves the invariant. -/
theorem Store.Invariant.step {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (hst : st.Invariant) : st'.Invariant := by
  cases h with
  | register _ _ h => exact step_register hst h
  | enroll _ _ _ _ h => exact step_enroll hst h
  | score _ _ _ _ h => exact step_score hst h
  | admit _ _ h => exact step_admit hst h
  | evaluate _ _ _ h => exact step_evaluate hst h

/-- No operation changes a registered study's identity, specification,
specification digest or score digest: after the operation a study row of the
same identity has them all, and under `Store.Invariant.studiesDistinct` that
row is the study row. -/
theorem specification_immutable {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') {s : Study} (hs : s ∈ st.studies) :
    ∃ s' ∈ st'.studies, s'.id = s.id ∧ s'.specification = s.specification ∧
      s'.specificationDigest = s.specificationDigest ∧ s'.scoreDigest = s.scoreDigest := by
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact ⟨s, List.mem_append_left _ hs, rfl, rfl, rfl, rfl⟩
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
    · exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
    · exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
  | evaluate id _ evalId h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
    · refine ⟨if s.id = id then { s with status := .terminal, terminalEvaluation := some evalId }
        else s, List.mem_map_of_mem hs, markTerminal_id id evalId s,
        markTerminal_specification id evalId s, markTerminal_specificationDigest id evalId s,
        markTerminal_scoreDigest id evalId s⟩

/-- No operation changes a study's terminal evaluation once it is set: for
the study row an identity finds, after the operation a study row of the same
identity has the same terminal evaluation, and under
`Store.Invariant.studiesDistinct` that row is the study row. The hypothesis
`hs` is a side condition binding the argument `s` to the row its identity
finds, not a check on the store's content; under the invariant it is
`Store.Invariant.study_of_mem`. -/
theorem terminal_set_once {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (s : Study) (hs : st.study s.id = some s) {tid : EvaluationId}
    (ht : s.terminalEvaluation = some tid) :
    ∃ s' ∈ st'.studies, s'.id = s.id ∧ s'.terminalEvaluation = some tid := by
  have hsmem := (Store.study_eq_some hs).1
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact ⟨s, List.mem_append_left _ hsmem, rfl, ht⟩
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact ⟨s, hsmem, rfl, ht⟩
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact ⟨s, hsmem, rfl, ht⟩
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨s, hsmem, rfl, ht⟩
    · exact ⟨s, hsmem, rfl, ht⟩
    · exact ⟨s, hsmem, rfl, ht⟩
  | evaluate id _ evalId h =>
    obtain ⟨s₀, _, hs₀, _, _, _, _, _, ⟨_, rfl⟩ | ⟨hB, rfl⟩⟩ := evaluate_ok h
    · exact ⟨s, hsmem, rfl, ht⟩
    · refine ⟨if s.id = id then { s with status := .terminal, terminalEvaluation := some evalId }
        else s, List.mem_map_of_mem hsmem, markTerminal_id id evalId s, ?_⟩
      by_cases hid : s.id = id
      · exfalso
        rw [hid, hs₀] at hs
        have hss : s₀ = s := Option.some.inj hs
        have hnone := hB.1
        rw [hss, ht] at hnone
        cases hnone
      · rw [ite_eq_right hid]
        exact ht

/-- Every enrollment row of the store before an operation is an enrollment
row of the store after it: `enroll` appends a row, and no other operation
changes the enrollment rows. -/
theorem enrollment_persists {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') {id : StudyId} {e : Enrollment} (he : (id, e) ∈ st.enrollmentRows) :
    (id, e) ∈ st'.enrollmentRows := by
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact he
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact List.mem_append_left _ he
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact he
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact he
    · exact he
    · exact he
  | evaluate _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact he
    · exact he

/-- Under the invariant, the accepted prefix of a study before an operation
is a prefix of its accepted prefix after it: `admit` appends an admission at
the position equal to the count of admissions, and no other operation
changes the admissions. -/
theorem acceptedPrefix_persists {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (hst : st.Invariant) (h : Step host st st') (id : StudyId) :
    acceptedPrefix (st.admissions id) <+: acceptedPrefix (st'.admissions id) := by
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact List.prefix_rfl
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact List.prefix_rfl
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact List.prefix_rfl
  | @admit id' unit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact List.prefix_rfl
    · exact List.prefix_rfl
    · show acceptedPrefix (st.admissions id) <+: acceptedPrefix
        (Store.rowsOf (st.admissionRows ++ [(id', ⟨(st.admissions id').length, unit⟩)]) id)
      rw [Store.rowsOf_append]
      split
      · rename_i heq
        simp only at heq
        subst heq
        rw [acceptedPrefix_append]
        · exact List.prefix_append _ _
        · intro b hb
          exact Nat.le_of_lt (position_lt_of_dense hst hb)
      · rw [List.append_nil]
        exact List.prefix_rfl
  | evaluate _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact List.prefix_rfl
    · exact List.prefix_rfl

/-- Every operation preserves `enrollmentsDense` for every study: `enroll`
appends the ordinal equal to the count, and no other operation changes the
enrollments. -/
theorem enrollmentsDense_preserved {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (id : StudyId) :
    enrollmentsDense st id = true → enrollmentsDense st' id = true := by
  intro hd
  unfold enrollmentsDense at hd ⊢
  rw [decide_eq_true_eq] at hd ⊢
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact hd
  | @enroll id' _ _ _ e _ h =>
    obtain ⟨_, _, _, hord, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    show (Store.rowsOf (st.enrollmentRows ++ [(id', e)]) id).map _ =
      List.range (Store.rowsOf (st.enrollmentRows ++ [(id', e)]) id).length
    rw [Store.rowsOf_append]
    split
    · rename_i heq
      simp only at heq
      subst heq
      rw [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
        List.length_nil, hord, List.range_succ]
      exact congrArg (· ++ [(st.enrollments id').length]) hd
    · rw [List.append_nil]
      exact hd
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact hd
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact hd
    · exact hd
    · exact hd
  | evaluate _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact hd
    · exact hd

/-- Every operation preserves `admissionsScored` for the study row an
identity finds: `admit` appends an admission only after its scores yield an
input, a score row never makes complete scores incomplete, and no other
operation changes the admissions or scores. The hypothesis `hs` is a side condition binding the
argument `s` to the row its identity finds, not a check on the store's
content; under the invariant it is `Store.Invariant.study_of_mem`. -/
theorem admissionsScored_preserved {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (s : Study) (hs : st.study s.id = some s) :
    admissionsScored st s = true → admissionsScored st' s = true := by
  intro hd
  unfold admissionsScored at hd ⊢
  rw [List.all_eq_true] at hd ⊢
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact hd
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact hd
  | @score id unit _ _ _ h =>
    obtain ⟨_, r, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    intro a ha
    have hc := hd a ha
    show scoresComplete _ (Store.scores { st with scoreRows := st.scoreRows ++ [(id, r)] } s.id a.unit) = true
    rw [scores_append]
    split
    · exact scoresComplete_append hc r
    · rw [List.append_nil]
      exact hc
  | @admit id unit _ _ h =>
    rcases admit_ok h with rfl | ⟨s₀, e, hs₀, _, _, _, _, ⟨_, rfl⟩ | ⟨hinput, rfl⟩⟩
    · exact hd
    · exact hd
    · intro a ha
      have ha' : a ∈ Store.rowsOf (st.admissionRows ++ [(id, ⟨(st.admissions id).length, unit⟩)]) s.id := ha
      rw [Store.rowsOf_append] at ha'
      split at ha'
      · rename_i heq
        simp only at heq
        rcases mem_append_singleton.mp ha' with hl | rfl
        · exact hd a hl
        · subst heq
          have hss : s₀ = s := Option.some.inj (hs₀.symm.trans hs)
          subst hss
          exact scoresComplete_of_inputOf hinput
      · rw [List.append_nil] at ha'
        exact hd a ha'
  | evaluate _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact hd
    · exact hd

/-- Every operation preserves `valuationFixed` for every study: no operation
changes a study row's score digest, and `register` refuses an existing
identity. -/
theorem valuationFixed_preserved {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (s : Study) :
    valuationFixed st s = true → valuationFixed st' s = true := by
  intro hd
  unfold valuationFixed Store.scoreDigest Store.study at hd ⊢
  rw [decide_eq_true_eq] at hd ⊢
  cases h with
  | register id spec h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    show ((st.studies ++ [Study.registered id spec]).find? _).map _ = _
    rw [List.find?_append]
    cases hf : st.studies.find? fun s' => Decidable.decide (s'.id = s.id) with
    | none =>
      rw [hf] at hd
      cases hd
    | some x =>
      rw [hf] at hd
      rw [Option.some_or]
      exact hd
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact hd
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact hd
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact hd
    · exact hd
    · exact hd
  | evaluate id _ evalId h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact hd
    · show ((st.studies.map fun a : Study =>
          if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
          else a).find? fun s' : Study => Decidable.decide (s'.id = s.id)).map Study.scoreDigest = _
      rw [List.find?_map]
      have hp : ((fun s' : Study => Decidable.decide (s'.id = s.id)) ∘ fun a : Study =>
          if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
          else a) = fun s' : Study => Decidable.decide (s'.id = s.id) := by
        funext a
        show Decidable.decide
          ((if a.id = id then
              { a with status := .terminal, terminalEvaluation := some evalId }
            else a).id = s.id) = _
        rw [markTerminal_id]
      rw [hp, Option.map_map]
      have hsd : (Study.scoreDigest ∘ fun a : Study =>
          if a.id = id then { a with status := .terminal, terminalEvaluation := some evalId }
          else a) = Study.scoreDigest := by
        funext a
        exact markTerminal_scoreDigest id evalId a
      rw [hsd]
      exact hd

/-- The score rows of a unit after an operation: unchanged, or with one row
appended. -/
private theorem scores_step {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (id : StudyId) (u : UnitId) :
    st'.scores id u = st.scores id u ∨ ∃ r, st'.scores id u = st.scores id u ++ [r] := by
  cases h with
  | register _ _ h =>
    obtain ⟨_, _, _, rfl, _⟩ := register_ok h
    exact .inl rfl
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact .inl rfl
  | score _ _ _ _ h =>
    obtain ⟨_, r, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    rw [scores_append]
    split
    · exact .inr ⟨r, rfl⟩
    · exact .inl (List.append_nil _)
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact .inl rfl
  | evaluate _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h <;> exact .inl rfl

/-- Under the invariant, the inputs of a registered study before an operation
are a prefix of its inputs after it. -/
theorem inputs_persists {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (hst : st.Invariant) (h : Step host st st') {s : Study} (hs : s ∈ st.studies) :
    inputs st s <+: inputs st' s := by
  obtain ⟨rest, hrest⟩ := acceptedPrefix_persists hst h s.id
  unfold inputs
  rw [← hrest, List.filterMap_append]
  refine ⟨_, congrArg (· ++ _) (filterMap_congr fun a ha => ?_)⟩
  obtain ⟨e, he, hunit, hinput⟩ := hst.admissionsScored s hs a ((mem_acceptedPrefix _ a).mp ha)
  have he' := (Store.mem_rowsOf _ _ _).mpr (enrollment_persists h ((Store.mem_rowsOf _ _ _).mp he))
  rw [← hunit, hst.enrollment_of_mem he, (hst.step h).enrollment_of_mem he', Option.bind_some,
    Option.bind_some, hunit]
  rcases scores_step h s.id a.unit with hsc | ⟨r, hsc⟩
  · rw [hsc]
  · rw [hsc, inputOf_append hinput r]

/-- Marking a study terminal keeps a store host-sound. -/
private theorem hostSound_markTerminal {Outcome : Type} {host : Host Outcome} {st : Store}
    (h : Store.HostSound host st) (id : StudyId) (evalId : EvaluationId) :
    Store.HostSound host (Store.markTerminal st id evalId) := by
  intro s' hs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
  by_cases hid : a.id = id
  · rw [ite_eq_left hid]
    exact h a ha
  · rw [ite_eq_right hid]
    exact h a ha

/-- Every store-changing operation keeps a store with the invariant
host-sound. -/
theorem Store.HostSound.step {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : Step host st st') (hst : st.Invariant) (hh : Store.HostSound host st) :
    Store.HostSound host st' := by
  have old : ∀ s ∈ st.studies, ∀ rules, host.rules? s.specification = some rules →
      ∀ e ∈ st.evaluations s.id,
        e.components = s.specification.evaluate rules ((inputs st' s).take e.prefixLength) := by
    intro s hs rules hr e he
    obtain ⟨rest, hrest⟩ := inputs_persists hst h hs
    rw [← hrest, List.take_append_of_le_length (hst.evaluationsPrefix s hs e he).1]
    exact hh s hs rules hr e he
  cases h with
  | register id _ h =>
    obtain ⟨_, hnone, _, rfl, _⟩ := register_ok h
    intro s hs rules hr e he
    rcases mem_append_singleton.mp hs with hs | rfl
    · exact old s hs rules hr e he
    · have he' : e ∈ st.evaluations id := he
      rw [(no_rows_of_unregistered hst hnone).2.2.2.2] at he'
      cases he'
  | enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact old
  | score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact old
  | admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact old
  | @evaluate id _ _ ev _ h =>
    obtain ⟨s₀, rules₀, hs₀, hr₀, _, _, _, hev, hst'⟩ := evaluate_ok h
    have mid : Store.HostSound host
        { st with evaluationRows := st.evaluationRows ++ [(id, ev)] } := by
      intro s hs rules hr e he
      rcases List.mem_append.mp ((Store.rowsOf_append _ _ _).subst (motive := (e ∈ ·)) he) with
        hold | hnew
      · exact hh s hs rules hr e hold
      · split at hnew
        · rename_i hid
          have hid' : id = s.id := hid
          obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans (hid' ▸ hst.study_of_mem hs))
          obtain rfl := Option.some.inj (hr₀.symm.trans hr)
          rw [List.mem_singleton.mp hnew, hev]
          exact (prefixWealth_eq_evaluate_of_hostSound hst hh hs hr).trans
            (congrArg _ (List.take_length).symm)
        · cases hnew
    rcases hst' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mid
    · exact hostSound_markTerminal mid _ _

/-! ### Registered studies and charges -/

/-- Each study naming an account has a matching charge. -/
def Store.ChargesComplete (st : Store) : Prop :=
  ∀ s ∈ st.studies, ∀ account, s.specification.budgetAccount = some account →
    ∃ c ∈ st.errorBudgetCharges,
      c.study = s.id ∧ c.account = account ∧ c.alpha = s.specification.alpha

/-- The charge check passes for every registered study exactly when charges are complete. -/
theorem chargesComplete_eq_true_iff (st : Store) :
    (∀ s ∈ st.studies, chargesComplete st s = true) ↔ st.ChargesComplete := by
  unfold Store.ChargesComplete
  apply forall_congr'
  intro s
  cases h : s.specification.budgetAccount <;> simp [chargesComplete, h, List.any_eq_true]

/-- The initial store has no studies to charge. -/
theorem Store.ChargesComplete.initial (budgets : List ErrorBudget) :
    (Store.initial budgets).ChargesComplete := by
  intro _ hs
  cases hs

/-- A successful operation preserves charge completeness. -/
theorem Store.ChargesComplete.step {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (hc : st.ChargesComplete) (h : Step host st st') : st'.ChargesComplete := by
  match h with
  | Step.register id spec h =>
    obtain ⟨_, _, charges, rfl, hcharges⟩ := register_ok h
    intro s hs account ha
    rcases mem_append_singleton.mp hs with hs | rfl
    · obtain ⟨c, hmem, hmatch⟩ := hc s hs account ha
      exact ⟨c, List.mem_append_left _ hmem, hmatch⟩
    · change spec.budgetAccount = some account at ha
      rcases hcharges with ⟨_, hn⟩ | ⟨a, _, hsome, _, _, rfl⟩
      · rw [hn] at ha
        cases ha
      · cases Option.some.inj (hsome.symm.trans ha)
        exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl⟩
  | Step.enroll _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := enroll_ok h
    exact hc
  | Step.score _ _ _ _ h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := score_ok h
    exact hc
  | Step.admit _ _ h =>
    rcases admit_ok h with rfl | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact hc
  | Step.evaluate id _ evalId h =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h
    · exact hc
    · intro s hs account ha
      obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hs
      rw [markTerminal_specification] at ha
      rw [markTerminal_id, markTerminal_specification]
      exact hc a hmem account ha

/-! ### Returned evaluations -/

/-- A successful evaluation stores its return value under a registered study. -/
theorem Store.Invariant.evaluate_mem {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (hst : st.Invariant) {id : StudyId} {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation} (h : st.evaluate host id verdicts evalId = .ok (e, st')) :
    e ∈ st'.evaluations id ∧ ∃ s, st'.study id = some s := by
  have hst' := hst.step (Step.evaluate id verdicts evalId h)
  have he : (id, e) ∈ st'.evaluationRows := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := evaluate_ok h <;>
      exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨s, hs, rfl⟩ := hst'.evaluationsRegistered id e he
  exact ⟨(Store.mem_rowsOf _ _ _).mpr he, s, hst'.study_of_mem hs⟩

private theorem terminal_rejection {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {e : Evaluation}
    (he : s.terminalEvaluation.bind st.evaluation = some e) (hr : e.decision = .rejectNull) :
    ∃ t ∈ st.evaluations s.id, t.decision = .rejectNull := by
  obtain ⟨tid, htid, hlookup⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t, ht, rfl, _⟩ := hst.terminal s hs tid htid
  cases Option.some.inj ((hst.evaluation_of_mem ht).symm.trans hlookup)
  exact ⟨e, ht, hr⟩

/-- A rejecting resumption returns a cached rejection or repeats the terminal rejection. -/
theorem Store.Invariant.resume_rejectNull {Outcome : Type} {host : Host Outcome} {st : Store}
    (hst : st.Invariant) {id : StudyId} {evalId : EvaluationId} {e : Evaluation}
    (h : st.resume host id evalId = .ok e) (hr : e.decision = .rejectNull) :
    ∃ t ∈ st.evaluations id, t.decision = .rejectNull := by
  unfold Store.resume at h
  split at h
  · cases h
  rename_i s hs
  obtain ⟨hmem, rfl⟩ := Store.study_eq_some hs
  dsimp only at h
  split at h
  · cases h
  split at h
  rename_i l hl
  split at h
  · cases h
    exact ⟨e, Store.latestEvaluation_mem hl, hr⟩
  all_goals
    split at h
    · cases h
    cases h
    dsimp only at hr
    split at hr
    · exact terminal_rejection hst hmem (by assumption) hr
    · cases hr

/-- A rejection in a study view or at its terminal pointer is stored under that study. -/
theorem Store.Invariant.read_rejectNull {st : Store} (hst : st.Invariant) {id : StudyId}
    {v : StudyView} (h : st.read id = .ok v)
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind st.evaluation = some e ∧ e.decision = .rejectNull) :
    ∃ t ∈ st.evaluations id, t.decision = .rejectNull := by
  unfold Store.read at h
  split at h
  · cases h
  rename_i s hs
  cases h
  obtain ⟨hmem, rfl⟩ := Store.study_eq_some hs
  rcases hr with hr | ⟨_, he, hr⟩
  · exact hr
  · exact terminal_rejection hst hmem he hr

end Savi
