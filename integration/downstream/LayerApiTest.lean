import Savi.Core
import Savi.Spec
import Savi.Runtime
import Savi.Theory
import Savi.ProtocolSoundness
import Savi.ProtocolStore

/-! A scored study registered through the public in-memory runtime. -/

open Savi

def spec : StudySpec :=
  { design := .scored, bound := 1, margin := 0, alpha := 1 / 20
    minAdmitted := 1, maxAdmitted := 10, stakes := .constantGrid [0]
    selection := .all, allocation := none, exclusions := [], conditions := []
    scoreDigest := Digest.ofBytes "identity-score-v1".toUTF8, budgetAccount := none }

def host : Host Rat :=
  { valuation := ⟨spec.scoreDigest, id, fun _ => none, fun _ => none⟩
    stakeRule := none }

-- Deterministic tickets for this single registration.
local instance : TicketSource Id where
  draw := ⟨0, by decide⟩

def registered : Bool :=
  let program : InMemory Rat Id StudyId := Runtime.register spec
  match InMemory.run program host (Store.initial []) with
  | .ok (studyId, store) => (store.study studyId).map Study.specification == some spec
  | .error _ => false

#check anytime_typeI_le
#check Protocol.execTrace_fromTape
#check InMemory.certified_anytime_typeI_le_assigned_sharp
#check ProtocolStore.ProtocolSqlContract.runMove_sound
#check @ProtocolStore.PostgresProtocol.runMove

def main : IO UInt32 := do
  unless registered do
    IO.eprintln "FAIL: registration did not store the study specification"
    return 1
  IO.println "PASS: public layer imports and in-memory registration"
  return 0
