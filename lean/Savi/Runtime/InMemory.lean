import Savi.Runtime.Ops

/-!
# The in-memory runtime

The runtime as a class over the host's effect monad with the seven
operations, identities drawn from the host's tickets, and the in-memory
runtime: the host in a reader, the store in a state and the refusals in an
exception layer over the host's monad, which supplies the tickets.

The host's entropy is drawn beyond the one ticket of each enrollment:
`register`, `evaluate` and `resume` each draw three tickets for an identity
before running their transition, `resume` on every branch, whether or not
the identity ends up in an evaluation it returns. A host that seeds or
scripts its entropy accounts for these draws.
-/

namespace Savi

/-- The runtime. `m` is the host's effect monad; persistence sits behind the
store. -/
class Runtime (m : Type → Type) [Monad m] where
  /-- Registers a study and returns its identity. -/
  register : StudySpec → m StudyId
  /-- Enrolls a unit and returns its enrollment. -/
  enroll : StudyId → UnitId → EnrollmentData → m Enrollment
  /-- Scores a unit; the value is clipped on entry for the score designs. -/
  score : StudyId → UnitId → Option Arm → Rat → m Unit
  /-- Admits a unit: `none` when admitted, else the rule that excludes it. -/
  admit : StudyId → UnitId → m (Option String)
  /-- Evaluates a study with the host's verdicts. -/
  evaluate : StudyId → List Verdict → m Evaluation
  /-- Restores the evaluation of the current accepted prefix: the stored
  evaluation when one matches it, otherwise one rebuilt by replay, which is
  not stored and whose identity names no stored row. A rebuilt evaluation
  carries the terminal decision when the study is terminal and `continue`
  otherwise, not the decision function applied to the verdicts it carries,
  so a host reads no decision from it: a decision is made by `evaluate`
  with the host's verdicts. -/
  resume : StudyId → m Evaluation
  /-- Reads a study with its relations. -/
  read : StudyId → m StudyView

/-- `width` lowercase hexadecimal digits of `n`, padded with leading
zeros. -/
def hexDigits (width : Nat) (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- Canonical uuid text (version 4, variant 1) from the 122 low bits of three
tickets: the 53 bits of the first, the 53 bits of the second and the 16 low
bits of the third, laid out from the most significant, with the version and
variant digits at their fixed places. -/
def uuidOfTickets (a b c : Ticket) : String :=
  let x : Nat := a.value * 2 ^ 69 + b.value * 2 ^ 16 + c.value % 2 ^ 16
  let timeLow := x / 2 ^ 90
  let timeMid := x / 2 ^ 74 % 2 ^ 16
  let timeHigh := x / 2 ^ 62 % 2 ^ 12
  let variant := x / 2 ^ 60 % 4
  let clock := x / 2 ^ 48 % 2 ^ 12
  let node := x % 2 ^ 48
  hexDigits 8 timeLow ++ "-" ++ hexDigits 4 timeMid ++ "-4" ++ hexDigits 3 timeHigh ++ "-" ++
    hexDigits 1 (8 + variant) ++ hexDigits 3 clock ++ "-" ++ hexDigits 12 node

/-- A study identity drawn from three tickets. -/
def StudyId.ofTickets (a b c : Ticket) : StudyId := ⟨uuidOfTickets a b c⟩

/-- An evaluation identity drawn from three tickets. -/
def EvaluationId.ofTickets (a b c : Ticket) : EvaluationId := ⟨uuidOfTickets a b c⟩

/-- The in-memory runtime: the host in a reader, the store in a state, the
refusals in an exception layer, over the host's monad, which supplies the
tickets. -/
abbrev InMemory (Outcome : Type) (m : Type → Type) : Type → Type :=
  ReaderT (Host Outcome) (StateT Store (ExceptT Error m))

/-- Runs the in-memory runtime under a host from a store, returning the
result with the store after it, or the refusal alone: a refused program
returns no store, so a host that needs the store from before the refusal
keeps its own copy. -/
def InMemory.run {Outcome : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : InMemory Outcome m α) (host : Host Outcome) (st : Store) :
    m (Except Error (α × Store)) :=
  ExceptT.run (StateT.run (ReaderT.run x host) st)

namespace InMemory

variable {Outcome : Type} {m : Type → Type} [Monad m] [TicketSource m]

/-- Draws one ticket from the host's entropy. -/
def draw : InMemory Outcome m Ticket := monadLift (TicketSource.draw : m Ticket)

/-- Draws canonical identity text from three tickets. -/
def identity : InMemory Outcome m String := do
  let a ← (draw : InMemory Outcome m Ticket)
  let b ← (draw : InMemory Outcome m Ticket)
  let c ← (draw : InMemory Outcome m Ticket)
  pure (uuidOfTickets a b c)

/-- Lifts a transition's result, raising its refusal. -/
def lift {α : Type} (r : Except Error α) : InMemory Outcome m α :=
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- Runs a transition under the host on the current store and keeps the
store it returns. -/
def transition {α : Type} (f : Host Outcome → Store → Except Error (α × Store)) :
    InMemory Outcome m α := do
  let host ← read
  let st ← get
  let (a, st') ← lift (f host st)
  set st'
  pure a

end InMemory

/-- The in-memory runtime: `register` draws a study identity and runs
`Store.register`; `enroll` draws the ticket and runs `Store.enroll`;
`evaluate` and `resume` draw an evaluation identity, `resume` before it is
known whether the stored row is returned; `resume` and `read` leave the
store as it is. -/
instance {Outcome : Type} {m : Type → Type} [Monad m] [TicketSource m] :
    Runtime (InMemory Outcome m) where
  register spec := do
    let id : StudyId := ⟨← InMemory.identity⟩
    InMemory.transition fun host st => (st.register host id spec).map fun st' => (id, st')
  enroll id unit data := do
    let ticket ← InMemory.draw
    InMemory.transition fun host st => st.enroll host id unit data ticket
  score id unit arm value :=
    InMemory.transition fun host st => (st.score host id unit arm value).map fun st' => ((), st')
  admit id unit := InMemory.transition fun host st => st.admit host id unit
  evaluate id verdicts := do
    let evalId : EvaluationId := ⟨← InMemory.identity⟩
    InMemory.transition fun host st => st.evaluate host id verdicts evalId
  resume id := do
    let evalId : EvaluationId := ⟨← InMemory.identity⟩
    InMemory.transition fun host st => (st.resume host id evalId).map fun e => (e, st)
  read id := InMemory.transition fun _ st => (Store.read id st).map fun v => (v, st)

end Savi
