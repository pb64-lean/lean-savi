import Savi.Protocol.Steps

/-! Pure interpreter, parametric in the state of the trusted ticket generator. -/

namespace Savi.Protocol

/-- A refused move returns no certified state. Tickets consumed by Runtime stay consumed. -/
inductive Refusal
  | policy
  | runtime (err : Error)
  | unexpectedExclusion (rule : String)
deriving DecidableEq, Repr

variable {O σ : Type}

/-- A pure backend with private entropy state threaded outside the actor interface. -/
abbrev memory (A : Authority O) (σ : Type) := InMemory.storage (m := StateM σ) A.host

/-- Protocol state for the pure interpreter. -/
abbrev MemoryState (A : Authority O) (σ : Type) := ProtocolState O (memory A σ)

/-- A certified state requires a proof of `Facts` for its store and journal under `A`.
The proof is erased during execution. -/
structure CertifiedState (A : Authority O) (σ : Type) where
  private mk ::
  state : MemoryState A σ
  /-- The backend projection and its journal satisfy all protocol obligations. -/
  facts : state.Invariant A

/-- Start a certified history only with distinct accounts and nonnegative bounds. -/
def CertifiedState.initial (A : Authority O) (σ : Type) (budgets : List ErrorBudget) :
    Option (CertifiedState A σ) :=
  let st := Store.initial budgets
  if valid : budgetsDistinct st ∧ budgetsNonneg st then
    some ⟨{ backend := st }, Facts.initial A budgets valid.1 valid.2⟩
  else none

private theorem operation {A : Authority O} {α : Type} {op : InMemory O (StateM σ) α}
    {st after : Store} {x : α} {seed : σ}
    (ok : ((op.run A.host st).run seed).1 = .ok (x, after)) :
    (memory A σ).Runs op st (.ok x) after := by
  refine ⟨?_, fun _ h => nomatch h⟩
  intro pred ret
  obtain ⟨y, hy⟩ := ret
  have eq : (y.run seed).1.val = .ok (x, after) := by
    rw [← hy] at ok
    exact ok
  change pred (.ok (x, after))
  exact eq ▸ (y.run seed).1.property

variable [TicketSource (StateM σ)]

private def drain (A : Authority O) (id : StudyId) (st : Store) :
    List Enrollment → StateM σ (Except Refusal Store)
  | [] => pure (.ok st)
  | e :: es => do
    match ← (Runtime.admit id e.unit : InMemory O (StateM σ) _).run A.host st with
    | .error err => return .error (.runtime err)
    | .ok (some rule, _) => return .error (.unexpectedExclusion rule)
    | .ok (none, next) => drain A id next es

private def execute (A : Authority O) (p : MemoryState A σ) :
    Plan O (InMemory O (StateM σ)) → StateM σ (Except Refusal (Reply × MemoryState A σ))
  | .refused => pure (.error .policy)
  | .localUpdate j => pure (.ok (.done, ⟨p.backend, j⟩))
  | .call op finish => do
    match ← op.run A.host p.backend with
    | .error err => return .error (.runtime err)
    | .ok (x, st) =>
      let (r, j) := finish x st
      return .ok (r, ⟨st, j⟩)
  | .drain id es => do
    match ← drain A id p.backend es with
    | .error err => return .error err
    | .ok st => return .ok (.done, ⟨st, p.journal⟩)

/-- Execute one move with the same dispatch that defines ProtocolStep. Only the host
supplies trusted moves. Actor strategies choose an ActorMove from their observations. -/
private def uncheckedRun (A : Authority O) (p : MemoryState A σ) (move : Move O) :
    StateM σ (Except Refusal (Reply × MemoryState A σ)) :=
  execute A p (plan A p move)

private theorem drain_runs {A : Authority O} {id : StudyId} {es : List Enrollment}
    {st after : Store} {seed : σ} (ok : ((drain A id st es).run seed).1 = .ok after) :
    Drain (memory A σ) id st es after := by
  induction es generalizing st seed with
  | nil =>
    change Except.ok st = Except.ok after at ok
    cases ok
    exact .nil
  | cons e es ih =>
    simp only [drain, StateT.run_bind] at ok
    generalize hop : ((Runtime.admit id e.unit : InMemory O (StateM σ) _).run A.host st).run seed =
      pair at ok
    rcases pair with ⟨err | ⟨_ | rule, next⟩, seed'⟩
    · cases ok
    · exact .cons (operation (seed := seed) (by rw [hop])) (ih (seed := seed') ok)
    · cases ok

private theorem unchecked_step {A : Authority O} {p q : MemoryState A σ} {move : Move O} {r : Reply}
    {seed : σ} (ok : ((uncheckedRun A p move).run seed).1 = .ok (r, q)) :
    ProtocolStep A p move r q := by
  unfold uncheckedRun at ok
  unfold ProtocolStep
  generalize plan A p move = cmd at *
  cases cmd with
  | refused => cases ok
  | localUpdate j =>
    change Except.ok (Reply.done, (⟨p.backend, j⟩ : MemoryState A σ)) = Except.ok (r, q) at ok
    cases ok
    exact ⟨rfl, rfl⟩
  | call op finish =>
    simp only [execute, StateT.run_bind] at ok
    generalize hop : (op.run A.host p.backend).run seed = pair at ok
    rcases pair with ⟨err | ⟨x, st⟩, seed'⟩
    · cases ok
    · cases ok
      exact ⟨x, st, operation (seed := seed) (by rw [hop]), rfl, rfl⟩
  | drain id es =>
    simp only [execute, StateT.run_bind] at ok
    generalize hop : (drain A id p.backend es).run seed = pair at ok
    rcases pair with ⟨err | st, seed'⟩
    · cases ok
    · cases ok
      exact ⟨drain_runs (seed := seed) (by rw [hop]), rfl, rfl⟩

/-- Execute one move on a certified state. Release changes only the journal.
Only a successful move returns a new state. Refusals retain the ticket generator
state reached by the backend. -/
def CertifiedState.run {A : Authority O} (p : CertifiedState A σ) (move : Move O) :
    StateM σ (Except Refusal (Reply × CertifiedState A σ)) := fun seed =>
  match h : (uncheckedRun A p.state move).run seed with
  | (.error err, next) => (.error err, next)
  | (.ok (r, q), next) =>
    let step := unchecked_step (A := A) (p := p.state) (move := move) (r := r) (q := q)
      (seed := seed) (by rw [h])
    (.ok (r, ⟨q, (step.sound (InMemory.sound A.host) p.facts).1⟩), next)

/-- For any pure ticket generator and seed, a successful certified execution realizes
the protocol step on the underlying states. -/
theorem run_step {A : Authority O} {p q : CertifiedState A σ} {move : Move O} {r : Reply}
    {seed : σ} (ok : ((p.run move).run seed).1 = .ok (r, q)) :
    ProtocolStep A p.state move r q.state := by
  simp only [CertifiedState.run, StateT.run] at ok
  split at ok
  · contradiction
  · rename_i reply state next h
    cases ok
    exact unchecked_step (seed := seed) (congrArg Prod.fst h)

/-- When dispatch selects a backend call and that call succeeds, the certified
runner returns its post-store, the planned reply and journal, and the advanced seed. -/
theorem run_call {A : Authority O} {p : CertifiedState A σ} {move : Move O}
    {α : Type} {op : InMemory O (StateM σ) α} {finish : α → Store → Reply × Journal O}
    {seed next : σ} {x : α} {st : Store}
    (dispatch : plan A p.state move = .call op finish)
    (ok : (op.run A.host p.state.backend).run seed = (.ok (x, st), next)) :
    ∃ q, (p.run move).run seed = (.ok ((finish x st).1, q), next) ∧
      q.state = ⟨st, (finish x st).2⟩ := by
  have h : (uncheckedRun A p.state move).run seed =
      (.ok ((finish x st).1, ⟨st, (finish x st).2⟩), next) := by
    rw [uncheckedRun, dispatch]
    simp only [execute, StateT.run_bind, ok]
    rfl
  simp only [CertifiedState.run, StateT.run]
  split <;> rename_i eq <;> rw [show uncheckedRun A p.state move seed = _ from h] at eq
  · cases eq
  · cases eq
    exact ⟨_, rfl, rfl⟩

/-- A successful enrollment consumes the first ticket of this call, even when
selection or an enrollment exclusion keeps the unit out of the eligible roster. -/
theorem run_request_ticket {A : Authority O} {p q : CertifiedState A σ}
    {i : StudyId} {u : UnitId} {idx : Nat} {data : EnrollmentData} {e : Enrollment} {seed : σ}
    (ok : ((p.run (.actor (.requestEnrollment i u idx data))).run seed).1 =
      .ok (.enrolled e, q)) :
    e.ticket = ((TicketSource.draw : StateM σ Ticket).run seed).1 := by
  simp only [CertifiedState.run, StateT.run] at ok
  split at ok
  · contradiction
  · rename_i reply state next h
    cases ok
    change (uncheckedRun A p.state (.actor (.requestEnrollment i u idx data))).run seed = _ at h
    simp only [uncheckedRun, plan, actorPlan] at h
    split at h <;> try cases h
    split at h <;> try cases h
    simp only [execute, StateT.run_bind] at h
    generalize hop : ((Runtime.enroll i u data : InMemory O (StateM σ) _).run
      A.host p.state.backend).run seed = pair at h
    rcases pair with ⟨err | ⟨x, st⟩, seed'⟩
    · cases h
    · cases h
      have raw : p.state.store.enroll A.host i u data
          ((TicketSource.draw : StateM σ Ticket).run seed).1 = .ok (e, st) := by
        have eq : ((Runtime.enroll i u data : InMemory O (StateM σ) _).run
            A.host p.state.backend).run seed =
            ((InMemory.transition (m := StateM σ) (fun host s => s.enroll host i u data
              ((TicketSource.draw : StateM σ Ticket).run seed).1)).run A.host p.state.store).run
              ((TicketSource.draw : StateM σ Ticket).run seed).2 := rfl
        rw [eq, InMemory.run_transition (m := StateM σ)] at hop
        exact congrArg Prod.fst hop
      exact Store.enroll_ticket raw

end Savi.Protocol
