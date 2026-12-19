import Savi.Runtime.InMemory
import Savi.Runtime.Preservation

/-!
# Storage

A storage backend of a runtime, the contract relating its results and store
changes to `Savi.Runtime.Ops`, and the in-memory runtime as a backend that
meets it.
-/

namespace Savi

/-! ### No operation or one -/

/-- No store-changing operation or one. -/
def StepOrNone {Outcome : Type} (host : Host Outcome) (st st' : Store) : Prop :=
  st' = st ∨ Step host st st'

section StepOrNone

variable {Outcome : Type} {host : Host Outcome} {st st' : Store}

/-- No operation or one preserves the invariant. -/
theorem StepOrNone.invariant (h : StepOrNone host st st') (hst : st.Invariant) :
    st'.Invariant := by
  rcases h with rfl | h
  · exact hst
  · exact hst.step h

/-- No operation or one keeps a store with the invariant host-sound. -/
theorem StepOrNone.hostSound (h : StepOrNone host st st') (hst : st.Invariant)
    (hh : Store.HostSound host st) : Store.HostSound host st' := by
  rcases h with rfl | h
  · exact hh
  · exact hh.step h hst

/-- A successful enrollment returns a row with the ticket it ran with. -/
theorem Store.enroll_ticket {id : StudyId} {unit : UnitId} {data : EnrollmentData}
    {ticket : Ticket} {e : Enrollment}
    (h : st.enroll host id unit data ticket = .ok (e, st')) : e.ticket = ticket := by
  unfold Store.enroll at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- A successful evaluation returns a row with the identity and the verdicts it ran with. -/
theorem Store.evaluate_row {id : StudyId} {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation} (h : st.evaluate host id verdicts evalId = .ok (e, st')) :
    e.id = evalId ∧ e.verdicts = verdicts := by
  unfold Store.evaluate at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h <;> (cases h; exact ⟨rfl, rfl⟩)

end StepOrNone

/-! ### Backends -/

/-- Two views agree up to the order of scores and exclusions. -/
def StudyView.Perm (v w : StudyView) : Prop :=
  v.study = w.study ∧ v.enrollments = w.enrollments ∧ v.admissions = w.admissions ∧
    v.evaluations = w.evaluations ∧ v.scores.Perm w.scores ∧ v.exclusions.Perm w.exclusions

/-- A storage backend of a runtime over `m` whose runs fail with `ε`. -/
structure Storage (m : Type → Type) (ε : Type) where
  /-- The states of the backend. -/
  State : Type
  /-- The store a state holds. -/
  view : State → Store
  /-- The identity under which the backend stores the study an identity names. -/
  key : StudyId → StudyId
  /-- A run of a program from a state, with its result and the state after it. -/
  Runs : {α : Type} → m α → State → Except ε α → State → Prop

namespace Storage

variable {Outcome : Type} {m : Type → Type} {ε : Type} (B : Storage m ε) (host : Host Outcome)

/-- Every run of `x` from a store with the invariant changes it by `t` when it returns and by
no operation or one when it fails. -/
def Refines {α : Type} (x : m α) (t : α → Store → Store → Prop) : Prop :=
  ∀ s r s', (B.view s).Invariant → B.Runs x s r s' →
    match r with
    | .ok a => t a (B.view s) (B.view s')
    | .error _ => StepOrNone host (B.view s) (B.view s')

/-- Every run of `x` leaves the store as it is. -/
def Reads {α : Type} (x : m α) : Prop :=
  ∀ s r s', B.Runs x s r s' → B.view s' = B.view s

variable [Monad m] [Runtime m]

/-- The operations of the runtime over the backend refine the transitions and reads
under `host`. -/
structure Sound : Prop where
  /-- A registration that returns an identity registers the study under it. -/
  register : ∀ spec, B.Refines host (Runtime.register spec) fun id st st' =>
    st.register host id spec = .ok st'
  /-- An enrollment that returns a row appends it under the ticket it carries. -/
  enroll : ∀ id unit data, B.Refines host (Runtime.enroll id unit data) fun e st st' =>
    st.enroll host (B.key id) unit data e.ticket = .ok (e, st')
  /-- A score that returns appends the score. -/
  score : ∀ id unit arm value, B.Refines host (Runtime.score id unit arm value) fun _ st st' =>
    st.score host (B.key id) unit arm value = .ok st'
  /-- An admission that returns admits the unit or excludes it as returned. -/
  admit : ∀ id unit, B.Refines host (Runtime.admit id unit) fun r st st' =>
    st.admit host (B.key id) unit = .ok (r, st')
  /-- An evaluation that returns a row appends it, its verdicts those submitted in some order. -/
  evaluate : ∀ id verdicts, B.Refines host (Runtime.evaluate id verdicts) fun e st st' =>
    e.verdicts.Perm verdicts ∧ st.evaluate host (B.key id) e.verdicts e.id = .ok (e, st')
  /-- `resume` leaves the store as it is. -/
  resume : ∀ id, B.Reads (Runtime.resume id)
  /-- `read` leaves the store as it is. -/
  read : ∀ id, B.Reads (Runtime.read id)
  /-- A successful resumption returns the evaluation computed on the store. -/
  resumeResult : ∀ id s e s', (B.view s).Invariant → B.Runs (Runtime.resume id) s (.ok e) s' →
    ∃ evalId, (B.view s).resume host (B.key id) evalId = .ok e
  /-- A successful read returns the study view up to the order of scores and exclusions. -/
  readResult : ∀ id s v s', (B.view s).Invariant → B.Runs (Runtime.read id) s (.ok v) s' →
    ∃ v₀, (B.view s).read (B.key id) = .ok v₀ ∧ v.Perm v₀
  /-- Every registered study's identity is a fixed point of `B.key`. -/
  keyFixed : ∀ d s, (B.view d).Invariant → s ∈ (B.view d).studies → B.key s.id = s.id

/-- A run of one operation of the runtime. -/
inductive Ran (s : B.State) : B.State → Prop
  /-- A run of `register`. -/
  | register {spec : StudySpec} {r : Except ε StudyId} {s' : B.State}
      (h : B.Runs (Runtime.register spec) s r s') : Ran s s'
  /-- A run of `enroll`. -/
  | enroll {id : StudyId} {unit : UnitId} {data : EnrollmentData} {r : Except ε Enrollment}
      {s' : B.State} (h : B.Runs (Runtime.enroll id unit data) s r s') : Ran s s'
  /-- A run of `score`. -/
  | score {id : StudyId} {unit : UnitId} {arm : Option Arm} {value : Rat} {r : Except ε Unit}
      {s' : B.State} (h : B.Runs (Runtime.score id unit arm value) s r s') : Ran s s'
  /-- A run of `admit`. -/
  | admit {id : StudyId} {unit : UnitId} {r : Except ε (Option String)} {s' : B.State}
      (h : B.Runs (Runtime.admit id unit) s r s') : Ran s s'
  /-- A run of `evaluate`. -/
  | evaluate {id : StudyId} {verdicts : List Verdict} {r : Except ε Evaluation} {s' : B.State}
      (h : B.Runs (Runtime.evaluate id verdicts) s r s') : Ran s s'
  /-- A run of `resume`. -/
  | resume {id : StudyId} {r : Except ε Evaluation} {s' : B.State}
      (h : B.Runs (Runtime.resume id) s r s') : Ran s s'
  /-- A run of `read`. -/
  | read {id : StudyId} {r : Except ε StudyView} {s' : B.State}
      (h : B.Runs (Runtime.read id) s r s') : Ran s s'

/-- Finitely many runs of operations in sequence. -/
def Reaches (s s' : B.State) : Prop := s' = s ∨ Relation.TransGen B.Ran s s'

variable {B host}

omit [Monad m] [Runtime m] in
private theorem Refines.stepOrNone {α : Type} {x : m α} {t : α → Store → Store → Prop}
    (hx : B.Refines host x t) (ht : ∀ a st st', t a st st' → Step host st st') {s s' : B.State}
    {r : Except ε α} (hs : (B.view s).Invariant) (h : B.Runs x s r s') :
    StepOrNone host (B.view s) (B.view s') := by
  have := hx s r s' hs h
  cases r with
  | ok a => exact Or.inr (ht a _ _ this)
  | error e => exact this

/-- A run of one operation from a store with the invariant changes it by no operation or
one. -/
theorem Sound.stepOrNone (hB : B.Sound host) {s s' : B.State} (hs : (B.view s).Invariant)
    (h : B.Ran s s') : StepOrNone host (B.view s) (B.view s') := by
  cases h with
  | register h => exact (hB.register _).stepOrNone (fun _ _ _ h => Step.register _ _ h) hs h
  | enroll h => exact (hB.enroll _ _ _).stepOrNone (fun _ _ _ h => Step.enroll _ _ _ _ h) hs h
  | score h => exact (hB.score _ _ _ _).stepOrNone (fun _ _ _ h => Step.score _ _ _ _ h) hs h
  | admit h => exact (hB.admit _ _).stepOrNone (fun _ _ _ h => Step.admit _ _ h) hs h
  | evaluate h =>
    exact (hB.evaluate _ _).stepOrNone (fun _ _ _ h => Step.evaluate _ _ _ h.2) hs h
  | resume h => exact Or.inl (hB.resume _ _ _ _ h)
  | read h => exact Or.inl (hB.read _ _ _ _ h)

/-- Runs of operations preserve the invariant of the store. -/
theorem Sound.invariant (hB : B.Sound host) {s s' : B.State} (h : B.Reaches s s')
    (hs : (B.view s).Invariant) : (B.view s').Invariant := by
  rcases h with rfl | h
  · exact hs
  · induction h with
    | single hr => exact (hB.stepOrNone hs hr).invariant hs
    | tail _ hr ih => exact (hB.stepOrNone ih hr).invariant ih

/-- Runs of operations keep a store with the invariant host-sound. -/
theorem Sound.hostSound (hB : B.Sound host) {s s' : B.State} (h : B.Reaches s s')
    (hs : (B.view s).Invariant) (hh : Store.HostSound host (B.view s)) :
    Store.HostSound host (B.view s') := by
  rcases h with rfl | h
  · exact hh
  · induction h with
    | single hr => exact (hB.stepOrNone hs hr).hostSound hs hh
    | tail h hr ih =>
      have hi := hB.invariant (Or.inr h) hs
      exact (hB.stepOrNone hi hr).hostSound hi ih

end Storage

/-! ### The in-memory runtime -/

namespace InMemory

variable {Outcome : Type} {m : Type → Type} [Monad m]

private theorem run_bind {α β : Type} (x : InMemory Outcome m α) (k : α → InMemory Outcome m β)
    (host : Host Outcome) (st : Store) :
    (x >>= k).run host st = x.run host st >>= fun r =>
      match r with
      | .ok p => (k p.1).run host p.2
      | .error e => pure (.error e) := by
  show ExceptT.run _ = _
  simp only [run, ReaderT.run_bind, StateT.run_bind, ExceptT.run_bind]
  exact congrArg _ (funext fun r => by cases r <;> rfl)

private theorem run_pure {α : Type} (a : α) (host : Host Outcome) (st : Store) :
    (pure a : InMemory Outcome m α).run host st = pure (.ok (a, st)) := rfl

private theorem run_read (host : Host Outcome) (st : Store) :
    (read : InMemory Outcome m (Host Outcome)).run host st = pure (.ok (host, st)) := rfl

private theorem run_get (host : Host Outcome) (st : Store) :
    (get : InMemory Outcome m Store).run host st = pure (.ok (st, st)) := rfl

private theorem run_set (host : Host Outcome) (st st' : Store) :
    (set st' : InMemory Outcome m PUnit).run host st = pure (.ok (⟨⟩, st')) := rfl

/-- Every result of running `x` from `st` under `host` satisfies `p`. -/
def Returns {α : Type} (x : InMemory Outcome m α) (host : Host Outcome) (st : Store)
    (p : Except Error (α × Store) → Prop) : Prop :=
  ∃ y : m { r : Except Error (α × Store) // p r }, Subtype.val <$> y = x.run host st

/-- Over `Id`, `Returns` is the predicate at the result. -/
theorem returns_id {α : Type} {x : InMemory Outcome Id α} {host : Host Outcome} {st : Store}
    {p : Except Error (α × Store) → Prop} : x.Returns host st p ↔ p (x.run host st) :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- The in-memory runtime under `host` as a storage backend: the store itself, kept when a run
is refused. -/
def storage (host : Host Outcome) : Storage (InMemory Outcome m) Error where
  State := Store
  view := id
  key := id
  Runs x st r st' :=
    (∀ p, x.Returns host st p → p (r.map fun a => (a, st'))) ∧ ∀ e, r = .error e → st' = st

/-- Over `Id`, a run is the result of `InMemory.run`. -/
theorem runs_id {α : Type} {x : InMemory Outcome Id α} {host : Host Outcome} {st st' : Store}
    {r : Except Error α} :
    (storage host).Runs x st r st' ↔
      x.run host st = r.map (fun a => (a, st')) ∧ ∀ e, r = .error e → st' = st :=
  ⟨fun h => ⟨(h.1 (· = x.run host st) (returns_id.mpr rfl)).symm, h.2⟩,
    fun h => ⟨fun _ hp => h.1 ▸ returns_id.mp hp, h.2⟩⟩

private theorem refines {α : Type} {host : Host Outcome} {x : InMemory Outcome m α}
    {t : α → Store → Store → Prop}
    (hx : ∀ st, x.Returns host st fun r => ∀ a st', r = .ok (a, st') → t a st st') :
    (storage host).Refines host x t := by
  intro st r st' _ h
  cases r with
  | ok a => exact h.1 _ (hx st) a st' rfl
  | error e => exact Or.inl (h.2 e rfl)

private theorem reads {α : Type} {host : Host Outcome} {x : InMemory Outcome m α}
    (hx : ∀ st, x.Returns host st fun r => ∀ a st', r = .ok (a, st') → st' = st) :
    (storage host).Reads x := by
  intro st r st' h
  cases r with
  | ok a => exact h.1 _ (hx st) a st' rfl
  | error e => exact h.2 e rfl

variable [LawfulMonad m]

private theorem run_throw {α : Type} (e : Error) (host : Host Outcome) (st : Store) :
    (throw e : InMemory Outcome m α).run host st = pure (.error e) := by
  show ExceptT.run (StateT.lift (throw e) st) = _
  simp [StateT.lift]

/-- Running a transition returns its result on the host and the store. -/
theorem run_transition {α : Type} (f : Host Outcome → Store → Except Error (α × Store))
    (host : Host Outcome) (st : Store) :
    (transition (m := m) f).run host st = pure (f host st) := by
  cases h : f host st <;>
    simp [transition, lift, run_bind, run_read, run_get, run_set, run_pure, run_throw, h,
      -bind_pure_comp]

variable {α : Type} {host : Host Outcome} {st : Store} {p : Except Error (α × Store) → Prop}

private theorem returns_transition {f : Host Outcome → Store → Except Error (α × Store)}
    (h : p (f host st)) : (transition (m := m) f).Returns host st p :=
  ⟨pure ⟨_, h⟩, by rw [map_pure, run_transition]⟩

variable [TicketSource m]

private theorem run_draw (host : Host Outcome) (st : Store) :
    (draw : InMemory Outcome m Ticket).run host st =
      (TicketSource.draw : m Ticket) >>= fun t => pure (.ok (t, st)) := by
  show ExceptT.run (StateT.run (ReaderT.run (monadLift (TicketSource.draw : m Ticket)) host) st) = _
  simp
  rfl

private theorem returns_draw {k : Ticket → InMemory Outcome m α}
    (h : ∀ t, (k t).Returns host st p) : (draw >>= k).Returns host st p :=
  ⟨TicketSource.draw >>= fun t => (h t).choose, by
    simp [run_bind, run_draw, fun t => (h t).choose_spec]⟩

private theorem returns_identity {k : String → InMemory Outcome m α}
    (h : ∀ s, (k s).Returns host st p) : (identity >>= k).Returns host st p := by
  unfold identity
  simp only [bind_assoc, pure_bind]
  exact returns_draw fun _ => returns_draw fun _ => returns_draw fun _ => h _

private theorem of_map_eq_ok {β γ : Type} {f : β → γ} {r : Except Error β} {c : γ}
    (h : r.map f = .ok c) : ∃ b, r = .ok b ∧ f b = c := by
  cases r with
  | error e => cases h
  | ok b => exact ⟨b, rfl, Except.ok.inj h⟩

private theorem returns_register (spec : StudySpec) (host : Host Outcome) (st : Store) :
    (Runtime.register spec : InMemory Outcome m StudyId).Returns host st fun r =>
      ∀ id st', r = .ok (id, st') → st.register host id spec = .ok st' :=
  returns_identity fun _ => returns_transition fun _ _ h => by
    obtain ⟨_, h, hc⟩ := of_map_eq_ok h
    cases hc
    exact h

private theorem returns_enroll (id : StudyId) (unit : UnitId) (data : EnrollmentData)
    (host : Host Outcome) (st : Store) :
    (Runtime.enroll id unit data : InMemory Outcome m Enrollment).Returns host st fun r =>
      ∀ e st', r = .ok (e, st') → st.enroll host id unit data e.ticket = .ok (e, st') :=
  returns_draw fun _ => returns_transition fun _ _ h => (Store.enroll_ticket h).symm ▸ h

private theorem returns_score (id : StudyId) (unit : UnitId) (arm : Option Arm) (value : Rat)
    (host : Host Outcome) (st : Store) :
    (Runtime.score id unit arm value : InMemory Outcome m Unit).Returns host st fun r =>
      ∀ u st', r = .ok (u, st') → st.score host id unit arm value = .ok st' :=
  returns_transition fun _ _ h => by
    obtain ⟨_, h, hc⟩ := of_map_eq_ok h
    cases hc
    exact h

private theorem returns_evaluate (id : StudyId) (verdicts : List Verdict) (host : Host Outcome)
    (st : Store) :
    (Runtime.evaluate id verdicts : InMemory Outcome m Evaluation).Returns host st fun r =>
      ∀ e st', r = .ok (e, st') →
        e.verdicts.Perm verdicts ∧ st.evaluate host id e.verdicts e.id = .ok (e, st') :=
  returns_identity fun _ => returns_transition fun _ _ h => by
    obtain ⟨hid, hv⟩ := Store.evaluate_row h
    rw [hid, hv]
    exact ⟨List.Perm.refl _, h⟩

/-- Every successful `register` is a `Step`. -/
theorem register_step (spec : StudySpec) (host : Host Outcome) (st : Store) :
    (Runtime.register spec : InMemory Outcome m StudyId).Returns host st fun r =>
      ∀ id st', r = .ok (id, st') → Step host st st' :=
  returns_identity fun _ => returns_transition fun _ _ h => by
    obtain ⟨_, h, hc⟩ := of_map_eq_ok h
    cases hc
    exact .register _ spec h

/-- Every successful `enroll` is a `Step`. -/
theorem enroll_step (id : StudyId) (unit : UnitId) (data : EnrollmentData) (host : Host Outcome)
    (st : Store) :
    (Runtime.enroll id unit data : InMemory Outcome m Enrollment).Returns host st fun r =>
      ∀ e st', r = .ok (e, st') → Step host st st' :=
  returns_draw fun t => returns_transition fun _ _ h => .enroll id unit data t h

/-- Every successful `score` is a `Step`. -/
theorem score_step (id : StudyId) (unit : UnitId) (arm : Option Arm) (value : Rat)
    (host : Host Outcome) (st : Store) :
    (Runtime.score id unit arm value : InMemory Outcome m Unit).Returns host st fun r =>
      ∀ u st', r = .ok (u, st') → Step host st st' :=
  returns_transition fun _ _ h => by
    obtain ⟨_, h, hc⟩ := of_map_eq_ok h
    cases hc
    exact .score id unit arm value h

/-- Every successful `admit` is a `Step`. -/
theorem admit_step (id : StudyId) (unit : UnitId) (host : Host Outcome) (st : Store) :
    (Runtime.admit id unit : InMemory Outcome m (Option String)).Returns host st fun r =>
      ∀ x st', r = .ok (x, st') → Step host st st' :=
  returns_transition fun _ _ h => Step.admit id unit h

/-- Every successful `evaluate` is a `Step`. -/
theorem evaluate_step (id : StudyId) (verdicts : List Verdict) (host : Host Outcome)
    (st : Store) :
    (Runtime.evaluate id verdicts : InMemory Outcome m Evaluation).Returns host st fun r =>
      ∀ e st', r = .ok (e, st') → Step host st st' :=
  returns_identity fun _ => returns_transition fun _ _ h => .evaluate id verdicts _ h

/-- Every successful `resume` leaves the store unchanged. -/
theorem resume_unchanged (id : StudyId) (host : Host Outcome) (st : Store) :
    (Runtime.resume id : InMemory Outcome m Evaluation).Returns host st fun r =>
      ∀ e st', r = .ok (e, st') → st' = st :=
  returns_identity fun _ => returns_transition fun _ _ h => by
    obtain ⟨_, _, hc⟩ := of_map_eq_ok h
    cases hc
    rfl

/-- Every successful `read` leaves the store unchanged. -/
theorem read_unchanged (id : StudyId) (host : Host Outcome) (st : Store) :
    (Runtime.read id : InMemory Outcome m StudyView).Returns host st fun r =>
      ∀ v st', r = .ok (v, st') → st' = st :=
  returns_transition fun _ _ h => by
    obtain ⟨_, _, hc⟩ := of_map_eq_ok h
    cases hc
    rfl

/-- The in-memory runtime meets the contract of a storage backend. -/
theorem sound (host : Host Outcome) : (storage (m := m) host).Sound host where
  register spec := refines fun st => returns_register spec host st
  enroll id unit data := refines fun st => returns_enroll id unit data host st
  score id unit arm value := refines fun st => returns_score id unit arm value host st
  admit id unit := refines fun st => (returns_transition fun _ _ h => h :
    (Runtime.admit id unit : InMemory Outcome m (Option String)).Returns host st fun r =>
      ∀ x st', r = .ok (x, st') → st.admit host id unit = .ok (x, st'))
  evaluate id verdicts := refines fun st => returns_evaluate id verdicts host st
  resume id := reads fun st => resume_unchanged id host st
  read id := reads fun st => read_unchanged id host st
  resumeResult id st e st' _ h := by
    have hx : (Runtime.resume id : InMemory Outcome m Evaluation).Returns host st fun r =>
        ∀ a s, r = .ok (a, s) → ∃ evalId, st.resume host id evalId = .ok a :=
      returns_identity fun _ => returns_transition fun _ _ hr => by
        obtain ⟨_, ha, heq⟩ := of_map_eq_ok hr
        cases heq
        exact ⟨_, ha⟩
    exact h.1 _ hx e st' rfl
  readResult id st v st' _ h := by
    have hx : (Runtime.read id : InMemory Outcome m StudyView).Returns host st fun r =>
        ∀ w s, r = .ok (w, s) → st.read id = .ok w :=
      returns_transition fun _ _ hr => by
        obtain ⟨_, hw, heq⟩ := of_map_eq_ok hr
        cases heq
        exact hw
    exact ⟨v, h.1 _ hx v st' rfl, rfl, rfl, rfl, rfl, .refl _, .refl _⟩
  keyFixed _ _ _ _ := rfl

end InMemory

end Savi
