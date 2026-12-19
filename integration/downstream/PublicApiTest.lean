import Savi

/-!
A consumer of the module: a study registered, enrolled, scored, admitted and
evaluated through the in-memory runtime in the same Lean application, with
the exact rationals of its evaluations asserted and one theorem of the
theory applied.
-/

open Savi

-- Importing the facade also supplies the PostgreSQL runtime instance.
example : Runtime (Store.Postgres Rat) := inferInstance

-- And the protocol over the store with its certified bounds.
#check @ProtocolStore.PostgresProtocol.runMove
#check @ProtocolStore.execSqlTrace_fromTape
#check @ProtocolStore.runSqlStrategy_receipt_mem_protocolRejections
#check @ProtocolStore.certified_anytime_typeI_le_assigned_sharp

/-- Tickets drawn in order from a counter. -/
abbrev Counter := StateT Nat Id

instance : TicketSource Counter where
  draw := do
    let n ← get
    set (n + 1)
    pure ⟨(n * 7919 + 12345) % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

/-- The all-zero digest. -/
def digest0 : Digest := ⟨ByteArray.mk (Array.replicate 32 0), rfl⟩

/-- A host whose outcomes are their own scores, with no exclusion rule. -/
def host : Host Rat where
  valuation :=
    { digest := digest0
      value := fun x => x
      excludeAtEnrollment := fun _ => none
      excludeByBaseline := fun _ => none }
  stakeRule := none

/-- A scored design with the stake components `1` and `1 / 2`, bound `2`,
threshold `2` and window `[2, 3]`. -/
def spec : StudySpec where
  design := .scored
  bound := 2
  margin := 0
  alpha := 1 / 2
  minAdmitted := 2
  maxAdmitted := 3
  stakes := .constantGrid [0, 1]
  selection := .all
  allocation := none
  exclusions := []
  conditions := []
  scoreDigest := digest0
  budgetAccount := none

/-- Two units scored `2` and `1`: the components are `[2, 3/2]` then
`[3, 15/8]`, the evidence `7/4` then `39/16`, and the second evaluation
rejects the null. -/
def program : InMemory Rat Counter (StudyId × Evaluation × Evaluation) := do
  let id ← Runtime.register spec
  let _ ← Runtime.enroll id ⟨"u1"⟩ ⟨[]⟩
  let _ ← Runtime.enroll id ⟨"u2"⟩ ⟨[]⟩
  Runtime.score id ⟨"u1"⟩ none 2
  Runtime.score id ⟨"u2"⟩ none 1
  let _ ← Runtime.admit id ⟨"u1"⟩
  let e1 ← Runtime.evaluate id []
  let _ ← Runtime.admit id ⟨"u2"⟩
  let e2 ← Runtime.evaluate id []
  pure (id, e1, e2)

-- Ville's inequality of the theory, applied at the threshold `2`.
open MeasureTheory in
example {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X F μ)
    (h0 : ∀ ω, X 0 ω = 1) (hnn : ∀ n ω, 0 ≤ X n ω) :
    μ {ω | ∃ n, (2 : ℝ) ≤ X n ω} ≤ ENNReal.ofReal (1 / 2) :=
  Savi.ville hX h0 hnn (by norm_num)

def fail (message : String) : IO UInt32 := do
  IO.eprintln s!"FAIL: {message}"
  return 1

def main : IO UInt32 := do
  match (InMemory.run program host (Store.initial [])).run' 0 with
  | .error e => fail s!"the runtime refused: {repr e}"
  | .ok ((id, e1, e2), st) =>
    unless e1.components == [2, 3 / 2] && e1.evidence == 7 / 4 && e1.decision == .continue do
      return ← fail "the first evaluation is not [2, 3/2] with evidence 7/4"
    unless e2.components == [3, 15 / 8] && e2.evidence == 39 / 16 && e2.decision == .rejectNull do
      return ← fail "the second evaluation is not [3, 15/8] with evidence 39/16 rejecting"
    let some study := st.study id
      | return ← fail "the study row is missing"
    unless enrollmentsDense st id && valuationFixed st study do
      return ← fail "the store fails a shipped check"
    IO.println "PASS: lean-savi consumed end to end"
    return 0
