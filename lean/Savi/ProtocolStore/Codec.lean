import Savi.Protocol.Runner
import Savi.Store.SqlSoundness
import Savi.Store.Check

/-!
# Protocol row codecs

The codec of an outcome type, the JSON text of enrollment data and the
parameters and rows of the protocol tables of `sql/migrations/0014_protocol.sql`.
-/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

/-! ### Outcomes -/

/-- The `bytea` text of an outcome type: every encoded outcome decodes to itself. -/
structure OutcomeCodec (O : Type) where
  /-- The stored bytes of an outcome. -/
  encode : O → ByteArray
  /-- The outcome of stored bytes. -/
  decode : ByteArray → Except Store.Error O
  /-- An encoded outcome decodes to itself. -/
  decode_encode : ∀ o, decode (encode o) = .ok o

namespace OutcomeCodec

/-- Bytes as themselves. -/
def bytes : OutcomeCodec ByteArray where
  encode := id
  decode := .ok
  decode_encode _ := rfl

/-- The unit outcome as no bytes. -/
def unit : OutcomeCodec Unit where
  encode _ := ByteArray.empty
  decode _ := .ok ()
  decode_encode _ := rfl

/-- The string of UTF-8 bytes. -/
def stringOfBytes (b : ByteArray) : Except Store.Error String :=
  match b.utf8Decode? with
  | some cs => .ok (String.ofList cs.toList)
  | none => .error (.corrupt "protocol_deliveries" "outcome" "not UTF-8")

/-- The UTF-8 bytes of a string decode to it. -/
theorem stringOfBytes_toByteArray (s : String) : stringOfBytes s.toByteArray = .ok s := by
  have h : s.toByteArray = s.toList.utf8Encode := by
    rw [← String.toByteArray_ofList, String.ofList_toList]
  rw [stringOfBytes, h, List.utf8Decode?_utf8Encode]
  exact congrArg Except.ok String.ofList_toList

/-- A string as its UTF-8 bytes. -/
def string : OutcomeCodec String where
  encode := String.toByteArray
  decode := stringOfBytes
  decode_encode := stringOfBytes_toByteArray

/-- The JSON text of a rational: its numerator and denominator. -/
def ratToText (q : Rat) : String := JsonText.render (.arr [.num q.num, .num q.den])

/-- The rational of the JSON text of a numerator and a positive denominator. -/
def ratOfText (s : String) : Except Store.Error Rat :=
  match JsonText.parse s with
  | .ok (.arr [.num n, .num d]) =>
    if 0 < d then .ok (mkRat n d.toNat)
    else .error (.corrupt "protocol_deliveries" "outcome" "denominator not positive")
  | _ => .error (.corrupt "protocol_deliveries" "outcome" "not a rational")

/-- The JSON text of a rational decodes to it. -/
theorem ratOfText_ratToText (q : Rat) : ratOfText (ratToText q) = .ok q := by
  simp only [ratOfText, ratToText, JsonText.parse_render]
  rw [ite_eq_left (Int.natCast_pos.mpr q.den_pos), Int.toNat_natCast, Rat.mkRat_self]

/-- A rational as the UTF-8 bytes of its JSON text. -/
def rat : OutcomeCodec Rat where
  encode q := (ratToText q).toByteArray
  decode b := stringOfBytes b >>= ratOfText
  decode_encode q := by
    rw [stringOfBytes_toByteArray]
    exact ratOfText_ratToText q

end OutcomeCodec

/-! ### Enrollment data -/

/-- The JSON value of enrollment data: its attributes as an array of pairs
of strings. -/
def dataToValue (d : EnrollmentData) : JsonText.Value :=
  .arr (d.attributes.map fun a => .arr [.str a.1, .str a.2])

/-- The attribute of a JSON pair of strings. -/
def attributeOfValue : JsonText.Value → Except Store.Error (String × String)
  | .arr [.str k, .str v] => .ok (k, v)
  | _ => .error (.corrupt "protocol_offers" "data" "not a pair of strings")

/-- The enrollment data of a JSON array of pairs of strings. -/
def dataOfValue : JsonText.Value → Except Store.Error EnrollmentData
  | .arr vs => (vs.mapM attributeOfValue).map EnrollmentData.mk
  | _ => .error (.corrupt "protocol_offers" "data" "not an array")

/-- The JSON text of enrollment data. -/
def dataToText (d : EnrollmentData) : String := JsonText.render (dataToValue d)

/-- The enrollment data of JSON text. -/
def dataOfText? (s : String) : Except Store.Error EnrollmentData :=
  match JsonText.parse s with
  | .ok v => dataOfValue v
  | .error e => .error (.corrupt "protocol_offers" "data" e)

/-- The JSON text of enrollment data decodes to it. -/
theorem dataOfText?_dataToText (d : EnrollmentData) : dataOfText? (dataToText d) = .ok d := by
  have h : ∀ l : List (String × String),
      (l.map fun a => JsonText.Value.arr [.str a.1, .str a.2]).mapM attributeOfValue = .ok l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  simp only [dataOfText?, dataToText, JsonText.parse_render, dataToValue, dataOfValue, h]
  rfl

/-! ### Parameters -/

/-- The parameters of `insert_protocol_offer.sql` for the offer at a source index. -/
def offerParams (idx : Nat) (x : Offer) : Except Store.Error InsertProtocolOffer.Params := do
  let sourceIdx ← int64Of "protocol_offers" "source_idx" idx
  pure { sourceIdx, unitId := x.unit.value, data := dataToText x.data }

/-- The parameters of `insert_protocol_release.sql` for the release at a position. -/
def releaseParams (seq : Nat) (unit : UnitId) : Except Store.Error InsertProtocolRelease.Params := do
  let seq ← int64Of "protocol_releases" "seq" seq
  pure { seq, unitId := unit.value }

/-- The parameters of `insert_protocol_study.sql` for a registered study. -/
def metaParams (id : StudyId) (sourceStart : Nat) (paused : Bool) :
    Except Store.Error InsertProtocolStudy.Params := do
  let sourceStart ← int64Of "protocol_studies" "source_start" sourceStart
  pure { studyId := id.value, sourceStart, paused }

/-- The parameters of `insert_protocol_allocation.sql` for the allocation of
a study at an ordinal. -/
def allocationParams (id : StudyId) (ordinal : Nat) (a : AllocationRecord) :
    Except Store.Error InsertProtocolAllocation.Params := do
  let ordinal ← int64Of "protocol_allocations" "ordinal" ordinal
  let sourceIdx ← int64Of "protocol_allocations" "source_idx" a.sourceIdx
  let allocationPrefix ← int64Of "protocol_allocations" "allocation_prefix" a.allocationPrefix
  let deliveryCount ← int64Of "protocol_allocations" "delivery_count" a.deliveryCount
  pure
    { studyId := id.value, ordinal, unitId := a.offer.unit.value, sourceIdx, allocationPrefix,
      deliveryCount }

/-- The parameters of `insert_protocol_commitment.sql` for the commitment of
a study at a position: a registration with its source start, or the
allocation of the study at an ordinal. -/
def commitmentParams (seq : Nat) (id : StudyId) (c : Commitment) (ordinal : Nat) :
    Except Store.Error InsertProtocolCommitment.Params := do
  let seq ← int64Of "protocol_commitments" "seq" seq
  match c with
  | .registration sourceStart =>
    let sourceStart ← int64Of "protocol_commitments" "source_start" sourceStart
    pure
      { seq, studyId := id.value, kind := "registration", sourceStart := some sourceStart,
        allocationOrdinal := none }
  | .allocation _ =>
    let ordinal ← int64Of "protocol_commitments" "allocation_ordinal" ordinal
    pure
      { seq, studyId := id.value, kind := "allocation", sourceStart := none,
        allocationOrdinal := some ordinal }

/-- The parameters of `insert_protocol_delivery.sql` for the delivery at a position. -/
def deliveryParams {O : Type} (codec : OutcomeCodec O) (seq : Nat) (d : Delivery O) :
    Except Store.Error InsertProtocolDelivery.Params := do
  let seq ← int64Of "protocol_deliveries" "seq" seq
  pure
    { seq, studyId := d.study.value, unitId := d.unit.value, arm := d.arm.map Arm.toDb,
      outcome := codec.encode d.outcome }

/-! ### Rows -/

/-- The offer of a row of `select_protocol_offers.sql` with its source index. -/
def offerOfRow (r : SelectProtocolOffers.Row) : Except Store.Error (Nat × Offer) := do
  let idx ← natOf "protocol_offers" "source_idx" r.val.sourceIdx
  let data ← dataOfText? r.val.data
  pure (idx, ⟨⟨r.val.unitId⟩, data⟩)

/-- The released unit of a row of `select_protocol_releases.sql` with its position. -/
def releaseOfRow (r : SelectProtocolReleases.Row) : Except Store.Error (Nat × UnitId) := do
  let seq ← natOf "protocol_releases" "seq" r.val.seq
  pure (seq, ⟨r.val.unitId⟩)

/-- The study of a row of `select_protocol_studies.sql` with its source start
and pause flag. -/
def metaOfRow (r : SelectProtocolStudies.Row) : Except Store.Error (StudyId × Nat × Bool) := do
  let sourceStart ← natOf "protocol_studies" "source_start" r.val.sourceStart
  pure (⟨r.val.studyId⟩, sourceStart, r.val.paused)

/-- The allocation record of its columns and the data of its offer. -/
def recordOf (table : String) (unitId : String) (sourceIdx allocationPrefix deliveryCount : Int64)
    (data : String) : Except Store.Error AllocationRecord := do
  let sourceIdx ← natOf table "source_idx" sourceIdx
  let allocationPrefix ← natOf table "allocation_prefix" allocationPrefix
  let deliveryCount ← natOf table "delivery_count" deliveryCount
  let data ← dataOfText? data
  pure ⟨⟨⟨unitId⟩, data⟩, sourceIdx, allocationPrefix, deliveryCount⟩

/-- The allocation of a row of `select_protocol_allocations.sql` with its
study and ordinal. -/
def allocationOfRow (r : SelectProtocolAllocations.Row) :
    Except Store.Error (StudyId × Nat × AllocationRecord) := do
  let ordinal ← natOf "protocol_allocations" "ordinal" r.val.ordinal
  let a ← recordOf "protocol_allocations" r.val.unitId r.val.sourceIdx r.val.allocationPrefix
    r.val.deliveryCount r.val.data
  pure (⟨r.val.studyId⟩, ordinal, a)

/-- The commitment of a row of `select_protocol_commitments.sql` with its
position and study: a registration carries its source start, an allocation
the record its study and ordinal name. -/
def commitmentOfRow (r : SelectProtocolCommitments.Row) :
    Except Store.Error (Nat × StudyId × Commitment) := do
  let missing (column : String) : Store.Error := .corrupt "protocol_commitments" column "missing"
  let some seq := r.val.seq | throw (missing "seq")
  let seq ← natOf "protocol_commitments" "seq" seq
  let some studyId := r.val.studyId | throw (missing "study_id")
  match r.val.kind, r.val.sourceStart, r.val.unitId, r.val.sourceIdx, r.val.allocationPrefix,
    r.val.deliveryCount, r.val.data with
  | some "registration", some sourceStart, _, _, _, _, _ =>
    let sourceStart ← natOf "protocol_commitments" "source_start" sourceStart
    pure (seq, ⟨studyId⟩, .registration sourceStart)
  | some "allocation", _, some unitId, some sourceIdx, some allocationPrefix, some deliveryCount,
      some data =>
    let a ← recordOf "protocol_commitments" unitId sourceIdx allocationPrefix deliveryCount data
    pure (seq, ⟨studyId⟩, .allocation a)
  | _, _, _, _, _, _, _ => throw (.corrupt "protocol_commitments" "kind" "not a commitment")

/-- The delivery of a row of `select_protocol_deliveries.sql` with its position. -/
def deliveryOfRow {O : Type} (codec : OutcomeCodec O) (r : SelectProtocolDeliveries.Row) :
    Except Store.Error (Nat × Delivery O) := do
  let seq ← natOf "protocol_deliveries" "seq" r.val.seq
  let outcome ← codec.decode r.val.outcome
  pure (seq, ⟨⟨⟨r.val.unitId⟩, r.val.arm.map Arm.ofDb, outcome⟩, ⟨r.val.studyId⟩⟩)

end Savi.ProtocolStore
