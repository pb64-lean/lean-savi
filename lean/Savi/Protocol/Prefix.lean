import Savi.Runtime.Storage

/-! The eligible roster, its admitted part and the first gap. -/

namespace Savi.Protocol

/-- Selection and enrollment exclusions are settled before any outcome is accepted. -/
def committedEnrollments (st : Store) (id : StudyId) : List Enrollment :=
  (st.enrollments id).filter fun e => e.selected && (st.excluded id e.unit).isNone

/-- Enrollments looked up in accepted admission order. -/
def admittedEnrollments (st : Store) (id : StudyId) : List Enrollment :=
  ((acceptedPrefix (st.admissions id)).map Admission.unit).filterMap (st.enrollment id)

/-- The part of the committed roster still awaiting admission. -/
def pendingCommitted (st : Store) (id : StudyId) : List Enrollment :=
  (committedEnrollments st id).filter fun e => !st.admitted id e.unit

/-- The input available for this enrollment, including both arms under paired scoring. -/
def available (st : Store) (s : Study) (e : Enrollment) : Option Input :=
  inputOf s.specification.design e (st.scores s.id e.unit)

/-- The settlement plan stops at the first incomplete committed enrollment. -/
def readyPrefix (st : Store) (s : Study) : List Enrollment :=
  (pendingCommitted st s.id).takeWhile fun e => (available st s e).isSome

/-- The plan is the longest prefix of pending commitments with complete inputs. -/
theorem readyPrefix_longestPrefix (st : Store) (s : Study) :
    (readyPrefix st s <+: pendingCommitted st s.id) ∧
    (∀ e ∈ readyPrefix st s, (available st s e).isSome) ∧
    (∀ xs, xs <+: pendingCommitted st s.id →
      (∀ e ∈ xs, (available st s e).isSome) → xs <+: readyPrefix st s) := by
  refine ⟨List.takeWhile_prefix _, List.all_eq_true.mp List.all_takeWhile, ?_⟩
  rintro xs ⟨tail, h⟩ ready
  unfold readyPrefix
  rw [← h, List.takeWhile_append_of_pos ready]
  exact ⟨_, rfl⟩

/-- The plan has strictly increasing enrollment ordinals. -/
theorem readyPrefix_ordered {st : Store} (h : st.Invariant) (s : Study) :
    (readyPrefix st s).Pairwise (fun a b => a.ordinal < b.ordinal) := by
  have sorted : ((st.enrollments s.id).map Enrollment.ordinal).Pairwise (· < ·) := by
    rw [h.enrollmentsDense]
    exact List.pairwise_lt_range
  exact (List.pairwise_map.mp sorted).sublist
    ((readyPrefix_longestPrefix st s).1.sublist.trans
      (List.filter_sublist.trans List.filter_sublist))

/-- Actual row order agrees with dense position order and follows the committed units. -/
def Ordered (st : Store) (id : StudyId) : Prop :=
  acceptedPrefix (st.admissions id) = st.admissions id ∧
    (acceptedPrefix (st.admissions id)).map Admission.position = List.range (st.admissions id).length ∧
    (st.admissions id).map Admission.unit <+: (committedEnrollments st id).map Enrollment.unit

/-- The accepted units are exactly the first admission-count many committed units. -/
theorem Ordered.exactPrefix {st : Store} {id : StudyId} (h : Ordered st id) :
    (acceptedPrefix (st.admissions id)).map Admission.unit =
      ((committedEnrollments st id).map Enrollment.unit).take (st.admissions id).length := by
  obtain ⟨tail, he⟩ := h.2.2
  rw [h.1, ← he, List.take_append_of_le_length (by simp)]
  exact (List.take_of_length_le (by simp)).symm

/-- The executable order check decides the protocol obligation on any store. -/
theorem admissionsOrdered_eq_true_iff (st : Store) (id : StudyId) :
    admissionsOrdered st id = true ↔ Ordered st id := by
  simp only [admissionsOrdered, admissionsDense, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rows, dense⟩, units⟩
    refine ⟨rows, dense, ?_⟩
    rw [rows] at units
    rw [units]
    exact List.take_prefix _ _
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.exactPrefix⟩

private theorem lookup_map {st : Store} {id : StudyId} (hi : st.Invariant)
    {es : List Enrollment} (h : es ⊆ st.enrollments id) :
    (es.map Enrollment.unit).filterMap (st.enrollment id) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.filterMap_cons_some (hi.enrollment_of_mem (h List.mem_cons_self)),
      ih (fun _ hx => h (List.mem_cons_of_mem _ hx))]

/-- Joining admissions to enrollments gives exactly the committed prefix. -/
theorem Ordered.enrollments {st : Store} {id : StudyId} (h : Ordered st id) (hi : st.Invariant) :
    admittedEnrollments st id = (committedEnrollments st id).take (st.admissions id).length := by
  unfold admittedEnrollments
  rw [h.exactPrefix, ← List.map_take]
  exact lookup_map hi fun _ hx => (List.mem_filter.mp (List.mem_of_mem_take hx)).1

/-- In particular the tickets are the committed tickets in order, with no omissions. -/
theorem Ordered.tickets {st : Store} {id : StudyId} (h : Ordered st id) (hi : st.Invariant) :
    (admittedEnrollments st id).map Enrollment.ticket =
      ((committedEnrollments st id).map Enrollment.ticket).take (st.admissions id).length := by
  rw [h.enrollments hi, List.map_take]

/-- The admitted enrollments have the same unit sequence as the actual rows. -/
theorem Ordered.units {st : Store} {id : StudyId} (h : Ordered st id) (hi : st.Invariant) :
    (admittedEnrollments st id).map Enrollment.unit = (st.admissions id).map Admission.unit := by
  rw [h.enrollments hi, List.map_take, ← h.exactPrefix, h.1]

/-- Filtering already admitted units leaves precisely the suffix after the accepted prefix. -/
theorem Ordered.split {st : Store} {id : StudyId} (h : Ordered st id) (hi : st.Invariant) :
    committedEnrollments st id = admittedEnrollments st id ++ pendingCommitted st id := by
  let rest := (committedEnrollments st id).drop (st.admissions id).length
  have eq : committedEnrollments st id = admittedEnrollments st id ++ rest := by
    rw [h.enrollments hi, List.take_append_drop]
  have nd : ((committedEnrollments st id).map Enrollment.unit).Nodup :=
    (hi.unitsDistinct id).sublist (List.filter_sublist.map _)
  rw [eq, List.map_append, h.units hi, List.nodup_append] at nd
  have skipped : (admittedEnrollments st id).filter (fun e => !st.admitted id e.unit) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have hm := List.mem_map_of_mem (f := Enrollment.unit) he
    rw [h.units hi] at hm
    obtain ⟨a, ha, hu⟩ := List.mem_map.mp hm
    simp [Store.admitted]
    exact ⟨a, ha, hu⟩
  have kept : rest.filter (fun e => !st.admitted id e.unit) = rest := by
    apply List.filter_eq_self.mpr
    intro e he
    simp only [Bool.not_eq_true']
    exact (Store.admitted_eq_false.mpr fun a ha =>
      nd.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem he))
  unfold pendingCommitted
  rw [eq, List.filter_append, skipped, kept, List.nil_append]

/-- Every accepted enrollment yields an input under its registered design. -/
theorem Ordered.complete {st : Store} {s : Study} (h : Ordered st s.id) (hi : st.Invariant)
    (hs : s ∈ st.studies) {e : Enrollment} (he : e ∈ admittedEnrollments st s.id) :
    (available st s e).isSome := by
  have hm := List.mem_map_of_mem (f := Enrollment.unit) he
  rw [h.units hi] at hm
  obtain ⟨a, ha, hu⟩ := List.mem_map.mp hm
  obtain ⟨x, hx, hxunit, hv⟩ := hi.admissionsScored s hs a ha
  rw [h.enrollments hi] at he
  have he' := (List.mem_filter.mp (List.mem_of_mem_take he)).1
  have := eq_of_nodup_map (hi.unitsDistinct s.id) hx he' (hxunit.trans hu)
  subst x
  rw [hu] at hv
  exact hv

/-- The accepted inputs are the available inputs of the admission join. -/
theorem inputs_eq_available (st : Store) (s : Study) :
    inputs st s = (admittedEnrollments st s.id).filterMap (available st s) := by
  unfold inputs admittedEnrollments
  rw [List.filterMap_filterMap, List.filterMap_map]
  generalize acceptedPrefix _ = rows
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [List.filterMap_cons, Function.comp_apply, ih]
    cases h : st.enrollment s.id a.unit with
    | none => rfl
    | some e =>
      simp only [Option.bind_some, available, (Store.enrollment_eq_some h).2]

/-- At every admission position the ticket of the enrolled unit is the ticket at
that index of the committed sequence. This is the pointwise form for TicketsAligned. -/
theorem Ordered.ticket_at {st : Store} {id : StudyId} (h : Ordered st id) (hi : st.Invariant)
    {a : Admission} (ha : a ∈ st.admissions id) {e : Enrollment} (he : e ∈ st.enrollments id)
    (hu : e.unit = a.unit) :
    ((committedEnrollments st id).map Enrollment.ticket)[a.position]? = some e.ticket := by
  obtain ⟨i, hrow⟩ := List.mem_iff_getElem?.mp ha
  have lt := (List.getElem?_eq_some_iff.mp hrow).choose
  have pos := congrArg (·[i]?) (hi.admissionsDense id)
  rw [h.1, List.getElem?_map, hrow, List.getElem?_range lt] at pos
  have unit := congrArg (·[i]?) h.exactPrefix
  rw [h.1, List.getElem?_map, hrow, List.getElem?_take_of_lt lt, List.getElem?_map] at unit
  obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp unit.symm
  have mem := (List.mem_filter.mp (List.mem_of_getElem? hx)).1
  have xe := eq_of_nodup_map (hi.unitsDistinct id) mem he (eq.trans hu.symm)
  rw [Option.some.inj pos, List.getElem?_map, hx, xe]
  rfl

end Savi.Protocol
