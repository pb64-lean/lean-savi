import Savi.Store.Basic
import Savi.Store.Decimal
import Savi.Store.Hex
import Savi.Store.Codec
import Savi.Store.Json
import Savi.Store.Load
import Savi.Store.Write
import Savi.Store.Frame
import Savi.Store.Postgres
import Savi.Store.Storage
import Savi.Store.Check
import Test.AxiomCheck

/-!
Axiom check of `Savi.Store`: every public theorem of the layer, including the
`Prop`-valued fields of `Storage.Transactional`, is enumerated
here by name, and the check fails unless each depends on no axiom outside
`propext`, `Classical.choice` and `Quot.sound` and unless every public
theorem of the layer is enumerated. The test modules of the layer hold no
theorem.
-/

axiom_check "Savi.Store" theorems [
  Savi.Store.Decimal.nat?_natDigits,
  Savi.Store.Decimal.int?_int,
  Savi.Store.Decimal.parse?_string,
  Savi.Store.Hex.value?_digit,
  Savi.Store.Hex.decode_encode,
  Savi.Digest.ofByteArray?_bytes,
  Savi.Digest.ofHexString?_toHexString,
  Savi.Store.Codec.natOfGroups_append,
  Savi.Store.Codec.natOfGroups_groups,
  Savi.Store.Codec.length_groups_pos,
  Savi.Store.Codec.intOfNumeric_mk,
  Savi.Store.Codec.intOfNumeric_numericOfNat,
  Savi.Store.Codec.intOfNumeric_numericOfInt,
  Savi.Store.Codec.ratOfPair_ratToPair,
  Savi.Store.Codec.natOfInt64?_ofNat,
  Savi.Store.Codec.natOfInt32?_ofNat,
  Savi.Ticket.ofInt64?_toInt64,
  Savi.Arm.ofDb_toDb,
  Savi.Arm.toDb_ofDb,
  Savi.Status.ofDb_toDb,
  Savi.Status.toDb_ofDb,
  Savi.Decision.ofLabel_toLabel,
  Savi.Store.Json.getObjVal?_mkObj,
  Savi.Store.Json.getObjVal?_mkObj_absent,
  Savi.Store.Json.decodeNat_encodeNat,
  Savi.Store.Json.decodeRat_encodeRat,
  Savi.Store.Json.decodeDigest_encodeDigest,
  Savi.Store.Json.decodeDesign_encodeDesign,
  Savi.Store.Json.decodeAccountId_encodeAccountId,
  Savi.Store.Json.decodeElems_map,
  Savi.Store.Json.decodeList_encodeList,
  Savi.Store.Json.decodeOption_encodeOption,
  Savi.Store.Json.decodeStakePolicy_encodeStakePolicy,
  Savi.Store.Json.decodeSelection_encodeSelection,
  Savi.Store.Json.decodeAllocation_encodeAllocation,
  Savi.Store.Json.decodeExclusionScope_encodeExclusionScope,
  Savi.Store.Json.decodeExclusionRule_encodeExclusionRule,
  Savi.Store.Json.decodeCondition_encodeCondition,
  Savi.Store.Json.encodeAllocation_ne_null,
  Savi.Store.Json.encodeAccountId_ne_null,
  Savi.Store.Json.keys_distinct,
  Savi.Store.Json.fields_keys,
  Savi.Store.Json.getObjVal?_encodeStudySpec,
  Savi.Store.Json.field_decodes,
  Savi.Store.Json.decodeStudySpec_encodeStudySpec,
  Savi.Store.terminalMarks_self,
  Savi.Store.appended_self,
  Savi.Store.Commits.register,
  Savi.Store.Commits.enroll,
  Savi.Store.Commits.score,
  Savi.Store.Commits.admit,
  Savi.Store.Commits.evaluate,
  Savi.Storage.Transactional.register,
  Savi.Storage.Transactional.enroll,
  Savi.Storage.Transactional.score,
  Savi.Storage.Transactional.admit,
  Savi.Storage.Transactional.evaluate,
  Savi.Storage.Transactional.resume,
  Savi.Storage.Transactional.read,
  Savi.Storage.Transactional.sound,
  Savi.Store.Postgres.sound
]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of Savi.Store"
  return 0
