import experiments.Model
import Savi.Runtime.Preservation

/-! Finalized per-unit outcomes recorded by the experiment event endpoint. -/

namespace Experiments

open Savi

/-- A batch validation failure is a client reply; a refused SAVI transition is
handled by the transaction owner. -/
inductive RecordError where
  | invalid (reply : Reply)
  | refused (error : Savi.Error)

private def recordEvent (c : Catalog) (s : Study) (st : Store) (event : Event) :
    Except RecordError (Store × Nat) :=
  if event.configName ≠ c.name || event.metricName ≠ c.metricName then
    .error (.invalid (failure 400 "metric_mismatch" "every event must name the registered experiment and metric"))
  else if event.value.abs > s.specification.bound then
    .error (.invalid (failure 400 "outcome_out_of_bounds" "finalized outcome exceeds the registered score bound"))
  else if (st.enrollment c.id event.unit).isNone then
    .error (.invalid (failure 409 "not_enrolled" "obtain an assignment before recording an outcome"))
  else match (st.scores c.id event.unit).head? with
    | some previous =>
      if previous.value ≠ event.value then
        .error (.invalid (failure 409 "outcome_conflict" "the unit already has a different finalized outcome"))
      else .ok (st, 1)
    | none =>
      ((st.score host c.id event.unit none event.value).mapError RecordError.refused).map
        (fun next => (next, 0))

private def recordFrom (c : Catalog) (s : Study) : List Event → Store → Nat →
    Except RecordError (Store × Nat)
  | [], st, duplicates => .ok (st, duplicates)
  | e :: es, st, duplicates => do
    let (next, count) ← recordEvent c s st e
    recordFrom c s es next (duplicates + count)

/-- Applies finalized outcomes in request order, preserving the first failure
and counting redeliveries of outcomes already stored with the same value. -/
def recordEvents (c : Catalog) (s : Study) (events : List Event) (st : Store) :
    Except RecordError (Store × Nat) := recordFrom c s events st 0

/-- Stores agree on all relations and on the order of each unit's score rows.
The relative physical order of score rows for different keys is immaterial. -/
def RecordEquivalent (a b : Store) : Prop :=
  { a with scoreRows := b.scoreRows } = b ∧ ∀ id u, a.scores id u = b.scores id u

private def finalized (u : UnitId) (value : Rat) : Score :=
  ⟨u, none, value, false⟩

private theorem score_bounded {c : Catalog} {s : Study} {st next : Store} {e : Event}
    (hs : st.study c.id = some s) (hb : e.value.abs ≤ s.specification.bound)
    (h : st.score host c.id e.unit none e.value = .ok next) :
    next = {st with scoreRows := st.scoreRows ++ [(c.id, finalized e.unit e.value)]} := by
  unfold Store.score at h
  rw [hs] at h
  simp only [clip_eq_of_abs_le hb, ne_eq, not_true_eq_false, decide_false] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

private theorem recordEvent_cases {c : Catalog} {s : Study} {e : Event}
    {st next : Store} {n : Nat} (hs : st.study c.id = some s)
    (h : recordEvent c s st e = .ok (next, n)) :
    (next = st ∧ st.scores c.id e.unit ≠ []) ∨
      (next = {st with scoreRows := st.scoreRows ++ [(c.id, finalized e.unit e.value)]} ∧
       st.scores c.id e.unit = [] ∧ st.score host c.id e.unit none e.value = .ok next) := by
  unfold recordEvent at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hbound
  split at h <;> try contradiction
  split at h
  · rename_i row hrow
    split at h <;> try contradiction
    cases h
    exact .inl ⟨rfl, fun hempty => by simp [hempty] at hrow⟩
  · rename_i hrow
    cases hscore : st.score host c.id e.unit none e.value with
    | error err => simp [hscore, Except.mapError, Except.map] at h
    | ok result =>
      simp [hscore, Except.mapError, Except.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨score_bounded hs (Rat.not_lt.mp hbound) hscore, List.head?_eq_none_iff.mp hrow, rfl⟩

private theorem scores_append (st : Store) (k : StudyId) (r : Score) (id : StudyId) (u : UnitId) :
    ({ st with scoreRows := st.scoreRows ++ [(k, r)] } : Store).scores id u =
      st.scores id u ++ (if k = id ∧ r.unit = u then [r] else []) := by
  simp only [Store.scores, Store.studyScores, Store.rowsOf_append, List.filter_append]
  split <;> split <;> simp_all

private theorem recordFrom_invariant (c : Catalog) (s : Study)
    (es : List Event) (st next : Store) (n d : Nat) (hs : st.study c.id = some s)
    (inv : st.Invariant) (run : recordFrom c s es st n = .ok (next, d)) :
    next.Invariant := by
  induction es generalizing st n with
  | nil => cases run; exact inv
  | cons e es ih =>
    simp only [recordFrom, Bind.bind, Except.bind] at run
    cases step : recordEvent c s st e with
    | error err => simp [step] at run
    | ok pair =>
      obtain ⟨mid, count⟩ := pair
      rw [step] at run
      rcases recordEvent_cases hs step with ⟨rfl, _⟩ | ⟨rfl, _, score⟩
      · exact ih _ _ hs inv run
      · apply ih _ _ _ _ run
        · exact hs
        · exact Store.Invariant.step (.score _ _ _ _ score) inv

/-- A successful finalized outcome batch preserves the runtime store invariant. -/
theorem recordEvents_invariant (c : Catalog) (s : Study) (events : List Event)
    (st next : Store) (duplicates : Nat) (hs : st.study c.id = some s)
    (inv : st.Invariant) (run : recordEvents c s events st = .ok (next, duplicates)) :
    next.Invariant := recordFrom_invariant c s events st next 0 duplicates hs inv run

private theorem recordFrom_spec (c : Catalog) (s : Study) (values : UnitId → Rat)
    (es : List Event) (st next : Store) (n d : Nat)
    (hs : st.study c.id = some s) (agree : ∀ e ∈ es, e.value = values e.unit)
    (run : recordFrom c s es st n = .ok (next, d)) :
    {st with scoreRows := next.scoreRows} = next ∧
    ∀ id u, next.scores id u =
      if st.scores id u = [] ∧ c.id = id ∧ u ∈ es.map Event.unit then
        [finalized u (values u)] else st.scores id u := by
  induction es generalizing st n with
  | nil => cases run; exact ⟨rfl, by simp⟩
  | cons e es ih =>
    simp only [recordFrom, Bind.bind, Except.bind] at run
    cases step : recordEvent c s st e with
    | error err => simp [step] at run
    | ok result =>
      obtain ⟨mid, count⟩ := result
      rw [step] at run
      have stepCases := recordEvent_cases hs step
      have frame : {st with scoreRows := mid.scoreRows} = mid := by
        rcases stepCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have study : mid.study c.id = some s := by rw [← frame]; exact hs
      obtain ⟨frame', lookup⟩ := ih mid (n + count) study (fun e h => agree e (.tail _ h)) run
      constructor
      · exact (congrArg (fun t : Store => {t with scoreRows := next.scoreRows}) frame).trans frame'
      · intro id u
        rw [lookup]
        have he := agree e (.head _)
        rcases stepCases with ⟨rfl, present⟩ | ⟨rfl, empty, _⟩
        · simp only [List.map_cons, List.mem_cons]
          by_cases hi : c.id = id
          · subst id
            by_cases hu : e.unit = u
            · subst u; simp [present]
            · simp [Ne.symm hu]
          · simp [hi]
        · rw [scores_append]
          simp only [finalized, List.map_cons, List.mem_cons]
          by_cases hi : c.id = id
          · subst id
            by_cases hu : e.unit = u
            · subst u; simp [empty, he]
            · simp [hu, Ne.symm hu]
          · simp [hi]

/-- Recording a successful consistent batch preserves all non-score relations
and existing score rows. Each delivered, previously unscored unit acquires
exactly one unclipped row containing its finalized value. -/
theorem recordEvents_spec (c : Catalog) (s : Study) (values : UnitId → Rat)
    (events : List Event) (st next : Store) (duplicates : Nat)
    (hs : st.study c.id = some s)
    (agree : ∀ e ∈ events, e.value = values e.unit)
    (run : recordEvents c s events st = .ok (next, duplicates)) :
    {st with scoreRows := next.scoreRows} = next ∧
    ∀ id u, next.scores id u =
      if st.scores id u = [] ∧ c.id = id ∧ u ∈ events.map Event.unit then
        [⟨u, none, values u, false⟩] else st.scores id u :=
  recordFrom_spec c s values events st next 0 duplicates hs agree run

/-- Successful batches from the same study state agree on every unit's score
rows and on every other relation when they deliver the same units with the
same finalized values. Delivery order and duplicate multiplicities are free. -/
theorem recordEvents_order_independent (c : Catalog) (s : Study) (values : UnitId → Rat)
    (xs ys : List Event) (st left right : Store) (nx ny : Nat)
    (hs : st.study c.id = some s)
    (hx : ∀ e ∈ xs, e.value = values e.unit) (hy : ∀ e ∈ ys, e.value = values e.unit)
    (same : ∀ u, u ∈ xs.map Event.unit ↔ u ∈ ys.map Event.unit)
    (rx : recordEvents c s xs st = .ok (left, nx))
    (ry : recordEvents c s ys st = .ok (right, ny)) : RecordEquivalent left right := by
  obtain ⟨fl, sl⟩ := recordEvents_spec c s values xs st left nx hs hx rx
  obtain ⟨fr, sr⟩ := recordEvents_spec c s values ys st right ny hs hy ry
  constructor
  · rw [← fl]
    exact fr
  · intro id u
    simp only [sl, sr, same]

private theorem score_ok_after_other (c : Catalog) (st : Store) (a e : Event)
    (other : a.unit ≠ e.unit) :
    let mid := {st with scoreRows := st.scoreRows ++ [(c.id, finalized a.unit a.value)]}
    (mid.score host c.id e.unit none e.value).isOk =
      (st.score host c.id e.unit none e.value).isOk := by
  dsimp only
  unfold Store.score
  rw [scores_append]
  simp only [finalized, other, and_false, ite_false, List.append_nil]
  simp only [Store.enrollment, Store.enrollments, Store.study]
  repeat first | rfl | split

private theorem scoreReply_ok (x : Except Savi.Error Store) :
    ((x.mapError RecordError.refused).map (fun t => (t, 0))).isOk = x.isOk := by
  cases x <;> rfl

private theorem recordEvent_accepts_next {c : Catalog} {s : Study} {a e : Event}
    {st mid : Store} {n : Nat} (hs : st.study c.id = some s)
    (consistent : a.unit = e.unit → a.value = e.value)
    (first : recordEvent c s st a = .ok (mid, n))
    (single : (recordEvent c s st e).isOk = true) :
    (recordEvent c s mid e).isOk = true := by
  rcases recordEvent_cases hs first with ⟨rfl, _⟩ | ⟨rfl, empty, _⟩
  · exact single
  unfold recordEvent at single ⊢
  split at single <;> try contradiction
  rename_i hname
  split at single <;> try contradiction
  rename_i hbound
  split at single <;> try contradiction
  rename_i henroll
  simp only [hname, hbound, Bool.false_eq_true, ite_false]
  simp only [Store.enrollment, Store.enrollments] at henroll ⊢
  simp only [henroll, Bool.false_eq_true, ite_false]
  rw [scores_append]
  by_cases hu : a.unit = e.unit
  · rw [← hu]; simp [empty, finalized, consistent hu, Except.isOk, Except.toBool]
  · simp only [finalized, hu, and_false, ite_false, List.append_nil]
    cases heads : (st.scores c.id e.unit).head? with
    | some r =>
      by_cases same : r.value = e.value <;>
        simp [heads, same, Except.isOk, Except.toBool] at single ⊢
    | none =>
      simp only [heads, scoreReply_ok] at single ⊢
      exact (score_ok_after_other c st a e hu).trans single

private theorem recordFrom_succeeds (c : Catalog) (s : Study) (values : UnitId → Rat)
    (es : List Event) (st : Store) (n : Nat) (hs : st.study c.id = some s)
    (agree : ∀ e ∈ es, e.value = values e.unit)
    (valid : ∀ e ∈ es, (recordEvent c s st e).isOk = true) :
    ∃ result, recordFrom c s es st n = .ok result := by
  induction es generalizing st n with
  | nil => exact ⟨_, rfl⟩
  | cons a es ih =>
    have accepted := valid a (.head _)
    cases h : recordEvent c s st a with
    | error err => simp [h, Except.isOk, Except.toBool] at accepted
    | ok pair =>
      obtain ⟨mid, count⟩ := pair
      have hs' : mid.study c.id = some s := by
        rcases recordEvent_cases hs h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hs
      have valid' : ∀ e ∈ es, (recordEvent c s mid e).isOk = true := by
        intro e he
        apply recordEvent_accepts_next hs _ h (valid e (.tail _ he))
        intro hu
        rw [agree a (.head _), agree e (.tail _ he), hu]
      simpa only [recordFrom, h, Bind.bind, Except.bind] using
        ih mid (n + count) hs' (fun e he => agree e (.tail _ he)) valid'

/-- Individually accepted events with consistent per-unit values are also
accepted together, including when any event is delivered more than once. -/
theorem recordEvents_valid (c : Catalog) (s : Study) (values : UnitId → Rat)
    (events : List Event) (st : Store) (hs : st.study c.id = some s)
    (agree : ∀ e ∈ events, e.value = values e.unit)
    (valid : ∀ e ∈ events, (recordEvents c s [e] st).isOk = true) :
    ∃ result, recordEvents c s events st = .ok result := by
  apply recordFrom_succeeds c s values events st 0 hs agree
  intro e he
  have hv := valid e he
  cases h : recordEvent c s st e with
  | error err => simp [recordEvents, recordFrom, h, Bind.bind, Except.bind,
      Except.isOk, Except.toBool] at hv
  | ok pair => rfl

end Experiments
