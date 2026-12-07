/-!
# Core value types

The identities, tickets, stakes, arms, designs, per-unit inputs, verdicts and
decisions that every layer of the library shares. This module imports
nothing outside the toolchain.
-/

namespace Savi

/-- A 32-byte identity: the digest of a study specification, of the host's
score function, of an accepted prefix, of the inputs to a condition, or of the
library build. -/
structure Digest where
  /-- The bytes of the digest. -/
  bytes : ByteArray
  /-- A digest has exactly 32 bytes. -/
  size : bytes.size = 32
deriving DecidableEq

instance : Repr Digest where
  reprPrec d _ := "Savi.Digest " ++ repr d.bytes.toList

/-- The digest with the given bytes, when there are exactly 32 of them. -/
def Digest.ofByteArray? (bytes : ByteArray) : Option Digest :=
  if h : bytes.size = 32 then some ⟨bytes, h⟩ else none

/-- An enrollment ticket: an integer in `[0, 2^53)`, drawn from the host's
entropy and stored at enrollment. -/
structure Ticket where
  /-- The value of the ticket. -/
  value : Nat
  /-- Tickets are below `2^53`. -/
  lt : value < 2 ^ 53
deriving DecidableEq, Repr

/-- The number of distinct tickets, `2^53`. -/
def Ticket.space : Nat := 2 ^ 53

/-- The value of every ticket is below `Ticket.space`. -/
theorem Ticket.value_lt_space (t : Ticket) : t.value < Ticket.space := t.lt

/-- The fraction of a component's wealth bet at one step. -/
structure Stake where
  /-- The stake as an exact rational. -/
  value : Rat
  /-- The stake is nonnegative. -/
  nonneg : 0 ≤ value
  /-- The stake is at most one. -/
  le_one : value ≤ 1
deriving DecidableEq, Repr

/-- The two arms of a comparative design. -/
inductive Arm
  | baseline
  | candidate
deriving DecidableEq, Repr

/-- How e-factors arise. -/
inductive Design
  /-- The host supplies an e-factor per unit. -/
  | direct
  /-- The host supplies a bounded score per unit. -/
  | scored
  /-- Two outcomes per unit; the score is candidate minus baseline. -/
  | paired
  /-- One arm per unit with a recorded propensity; the score is
  inverse-propensity weighted. -/
  | assigned
deriving DecidableEq, Repr

/-- The per-unit input to the e-factor, derived from the stored values. -/
inductive Input
  /-- The host's e-factor for the unit. -/
  | direct (e : Rat)
  /-- The clipped score of the unit. -/
  | scored (d : Rat)
  /-- The stored, clipped candidate score minus the stored, clipped baseline
  score. Their difference lies in `[-2 * bound, 2 * bound]` for a valid paired
  study. The e-factor clips the difference to `[-bound, bound]`. -/
  | paired (d : Rat)
  /-- The observed arm, the recorded propensity of the candidate arm, and
  the clipped score of the observed outcome. -/
  | assigned (arm : Arm) (p : Rat) (d : Rat)
deriving DecidableEq, Repr

/-- A verdict on a registered condition, supplied per evaluation and stored
verbatim. -/
structure Verdict where
  /-- The name of the registered condition. -/
  name : String
  /-- Whether the condition holds. -/
  holds : Bool
  /-- The digest of what the host evaluated. -/
  inputsDigest : Digest
deriving DecidableEq, Repr

/-- The decision after an evaluation. -/
inductive Decision
  /-- The study continues. -/
  | continue
  /-- The accepted prefix has reached the registered minimum, the evidence
  reached `1 / alpha`, and every condition holds. -/
  | rejectNull
  /-- The accepted prefix has reached the registered minimum and the evidence
  reached `1 / alpha`, but the named conditions fail. -/
  | vetoed (failing : List String)
  /-- The accepted prefix reached the registered maximum without rejection. -/
  | exhausted
deriving DecidableEq, Repr

/-- Whether a decision ends the study: every decision other than `continue`. -/
def Decision.isTerminal : Decision → Bool
  | .continue => false
  | _ => true

/-- A decision is terminal exactly when it is not `continue`. -/
theorem Decision.isTerminal_iff (d : Decision) : d.isTerminal = true ↔ d ≠ .continue := by
  cases d <;> simp [Decision.isTerminal]

end Savi
