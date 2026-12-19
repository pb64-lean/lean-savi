import Savi.ProtocolStore.Codec
import Savi.ProtocolStore.RoundTrip
import Savi.ProtocolStore.Ops
import Savi.ProtocolStore.Soundness
import Savi.ProtocolStore.Postgres
import Savi.ProtocolStore.Check
import Test.AxiomCheck

/-!
Axiom check of `Savi.ProtocolStore`: every public theorem of the layer,
including the `Prop`-valued fields of `OutcomeCodec` and
`ProtocolSqlContract`, is enumerated here by name, and the check fails
unless each depends on no axiom outside `propext`, `Classical.choice` and
`Quot.sound` and unless every public theorem of the layer is enumerated.
The test modules of the layer hold no public theorem.
-/

axiom_check "Savi.ProtocolStore" theorems [
  Savi.ProtocolStore.OutcomeCodec.decode_encode,
  Savi.ProtocolStore.OutcomeCodec.stringOfBytes_toByteArray,
  Savi.ProtocolStore.OutcomeCodec.ratOfText_ratToText,
  Savi.ProtocolStore.dataOfText?_dataToText,
  Savi.ProtocolStore.offerOfRow_offerParams,
  Savi.ProtocolStore.releaseOfRow_releaseParams,
  Savi.ProtocolStore.metaOfRow_metaParams,
  Savi.ProtocolStore.allocationOfRow_allocationParams,
  Savi.ProtocolStore.commitmentOfRow_registration,
  Savi.ProtocolStore.commitmentOfRow_allocation,
  Savi.ProtocolStore.deliveryOfRow_deliveryParams,
  Savi.ProtocolStore.ProtocolSqlContract.toSqlContract,
  Savi.ProtocolStore.ProtocolSqlContract.pureKeeps,
  Savi.ProtocolStore.ProtocolSqlContract.drawKeeps,
  Savi.ProtocolStore.ProtocolSqlContract.rawFixed,
  Savi.ProtocolStore.ProtocolSqlContract.snapshotKeeps,
  Savi.ProtocolStore.ProtocolSqlContract.commitKeeps,
  Savi.ProtocolStore.ProtocolSqlContract.runtimeKeeps,
  Savi.ProtocolStore.ProtocolSqlContract.lockProtocol,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolOffers,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolReleases,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolStudies,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolAllocations,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolCommitments,
  Savi.ProtocolStore.ProtocolSqlContract.selectProtocolDeliveries,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolOffer,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolRelease,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolStudy,
  Savi.ProtocolStore.ProtocolSqlContract.updateProtocolPaused,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolAllocation,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolCommitment,
  Savi.ProtocolStore.ProtocolSqlContract.insertProtocolDelivery,
  Savi.ProtocolStore.ProtocolSqlContract.runMove_sound,
  Savi.ProtocolStore.ProtocolSqlContract.runMove_enroll_ticket,
  Savi.ProtocolStore.ProtocolSqlContract.resume_keeps
]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of Savi.ProtocolStore"
  return 0
