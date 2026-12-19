import Savi.Protocol.Transitions

/-! Settlement executes the entire ready prefix, with one refinement proof per admission. -/

namespace Savi.Protocol

variable {O : Type} {A : Authority O} {st after : Store} {j : Journal O} {id : StudyId}
  {m : Type → Type} {ε : Type} {B : Storage m ε}

private theorem baseline (A : Authority O) (s : Study) (rows : List Score) :
    Store.baselineExclusion A.host s rows = .ok none := by
  unfold Store.baselineExclusion
  cases s.specification.design <;> cases baselineScore? rows <;>
    simp [A.noBaselineExclusions]

private theorem admission {u : UnitId} (op : Store.admit A.host id u st = .ok (none, after)) :
    after = { st with admissionRows := st.admissionRows ++ [(id, ⟨(st.admissions id).length, u⟩)] } := by
  unfold Store.admit at op
  iterate 4 split at op <;> try contradiction
  · cases op
  iterate 3 split at op <;> try contradiction
  rw [baseline] at op
  cases op
  rfl

private theorem position_le (h : st.Invariant) {a : Admission} (ha : a ∈ st.admissions id) :
    a.position ≤ (st.admissions id).length := by
  have mem := List.mem_map_of_mem (f := Admission.position) ((mem_acceptedPrefix _ a).mpr ha)
  rw [h.admissionsDense] at mem
  exact Nat.le_of_lt (List.mem_range.mp mem)

private theorem next (h : Facts A st j) {u : UnitId}
    (pre : (st.admissions id).map Admission.unit ++ [u] <+:
      (committedEnrollments st id).map Enrollment.unit)
    (op : Store.admit A.host id u st = .ok (none, after)) :
    Facts A after j := by
  have step := Step.admit _ _ op
  have hist := Provenance.settle h.provenance op
  rw [admission op] at step hist ⊢
  refine { h with
    invariant := h.invariant.step step
    hostSound := h.hostSound.step step h.invariant
    charges := h.charges.step step
    provenance := hist
    ordered := ?_ }
  intro i
  unfold Ordered Store.admissions
  rw [Store.rowsOf_append]
  by_cases eq : id = i
  · subst i
    simp only [↓reduceIte]
    have dense := (h.invariant.step step).admissionsDense id
    simp only [Store.admissions, Store.rowsOf_append, ↓reduceIte] at dense
    exact ⟨(acceptedPrefix_append (st.admissions id) _ (fun _ ha => position_le h.invariant ha)).trans
      (by rw [(h.ordered id).1]; rfl), dense, by rw [List.map_append]; exact pre⟩
  · simp only [eq, ↓reduceIte, List.append_nil]
    exact h.ordered i

/-- At settlement the admission rows cover the entire complete initial segment of
the committed roster, including any admissions made before this settlement. -/
def Settled (st : Store) (s : Study) : Prop :=
  (st.admissions s.id).map Admission.unit =
    ((committedEnrollments st s.id).takeWhile fun e => (available st s e).isSome).map Enrollment.unit

variable [Monad m] [Runtime m]

private theorem drain_effect (sound : B.Sound A.host) {b z : B.State} {es : List Enrollment}
    (run : Drain B id b es z) (h : Facts A (B.view b) j)
    (key : B.key id = id)
    (pre : ((B.view b).admissions id).map Admission.unit ++ es.map Enrollment.unit <+:
      (committedEnrollments (B.view b) id).map Enrollment.unit) :
    Facts A (B.view z) j ∧ Fixed (B.view b) (B.view z) ∧
    (B.view z).scoreRows = (B.view b).scoreRows ∧
    ((B.view z).admissions id).map Admission.unit =
      ((B.view b).admissions id).map Admission.unit ++ es.map Enrollment.unit := by
  induction run with
  | nil => exact ⟨h, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp⟩
  | @cons b c z e es first rest ih =>
    have op : Store.admit A.host (B.key id) e.unit (B.view b) = .ok (none, B.view c) :=
      sound.admit _ _ _ _ _ h.invariant first
    rw [key] at op
    have row := admission op
    have units : ((B.view c).admissions id).map Admission.unit =
        ((B.view b).admissions id).map Admission.unit ++ [e.unit] := by
      simp [row, Store.admissions, Store.rowsOf_append]
    have one := next h (id := id) (u := e.unit) (after := B.view c) (by
      refine List.IsPrefix.trans ?_ pre
      rw [List.prefix_append_right_inj, List.map_cons]
      exact ⟨_, rfl⟩) op
    obtain ⟨hz, fix, sc, adm⟩ := ih one (by
      rw [units, List.append_assoc]
      simpa only [row, committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions,
        List.map_cons, List.singleton_append] using pre)
    rw [row] at fix sc
    exact ⟨hz, fix, sc, by rw [adm, units, List.append_assoc, List.map_cons, List.singleton_append]⟩

/-- The actual drain preserves the invariant, leaves the roster, scores and evaluations
unchanged and reaches the maximal complete prefix. -/
theorem Drain.settles (sound : B.Sound A.host) {b z : B.State} {s : Study}
    (h : Facts A (B.view b) j) (hs : (B.view b).study id = some s)
    (run : Drain B id b (readyPrefix (B.view b) s) z) :
    Facts A (B.view z) j ∧ Fixed (B.view b) (B.view z) ∧ Settled (B.view z) s := by
  obtain ⟨mem, rfl⟩ := Store.study_eq_some hs
  have ord := h.ordered s.id
  have split := ord.split h.invariant
  have eq : (((committedEnrollments (B.view b) s.id).takeWhile fun e =>
      (available (B.view b) s e).isSome).map Enrollment.unit) =
      ((B.view b).admissions s.id).map Admission.unit ++
        (readyPrefix (B.view b) s).map Enrollment.unit := by
    rw [split, List.takeWhile_append_of_pos (fun _ he => ord.complete h.invariant mem he),
      List.map_append, ord.units h.invariant]
    rfl
  have pre := (List.takeWhile_prefix (l := committedEnrollments (B.view b) s.id)
    (fun e => (available (B.view b) s e).isSome)).map Enrollment.unit
  rw [eq] at pre
  obtain ⟨hz, fix, sc, adm⟩ := drain_effect sound run h
    (sound.keyFixed b s h.invariant mem) pre
  refine ⟨hz, fix, ?_⟩
  unfold Settled
  rw [adm, ← eq]
  simp only [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions,
    available, Store.scores, Store.studyScores, fix.2.1, fix.2.2.1, sc]

end Savi.Protocol
