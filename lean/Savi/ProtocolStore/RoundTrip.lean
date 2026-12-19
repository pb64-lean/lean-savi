import Savi.ProtocolStore.Codec

/-! # Selected protocol rows from insertion parameters -/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

private theorem bind_ok {α β : Type} {x : Except Store.Error α} {f : α → Except Store.Error β}
    {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem int64_ok {t c : String} {n : Nat} {i : Int64} (h : int64Of t c n = .ok i) :
    n < 2 ^ 63 ∧ i = Int64.ofNat n := by
  unfold int64Of Codec.int64OfNat? at h
  by_cases hn : n < 2 ^ 63
  · rw [ite_eq_left hn] at h
    cases h
    exact ⟨hn, rfl⟩
  · rw [ite_eq_right hn] at h
    cases h

private theorem zero_le {n : Nat} (h : n < 2 ^ 63) :
    (compare (0 : Int64) (Int64.ofNat n) != .gt) = true := by
  rw [bne_iff_ne, Pgx.Constraint.SourceEvaluation.int64_compare, Int64.toInt_ofNat_of_lt h]
  simp [Int.compare_ne_gt]

private theorem natOf_ofNat (t c : String) {n : Nat} (h : n < 2 ^ 63) :
    natOf t c (Int64.ofNat n) = .ok n := by
  unfold natOf
  rw [Codec.natOfInt64?_ofNat h]

private theorem map_arm (a : Option Arm) : (a.map Arm.toDb).map Arm.ofDb = a := by
  cases a <;> simp [Arm.ofDb_toDb]

/-- Inserted offer parameters yield a valid row decoding to the offer at its index. -/
theorem offerOfRow_offerParams {idx : Nat} {x : Offer} {p : InsertProtocolOffer.Params}
    (h : offerParams idx x = .ok p) :
    ∃ r : SelectProtocolOffers.Row, r.val = ⟨p.sourceIdx, p.unitId, p.data⟩ ∧
      offerOfRow r = .ok (idx, x) := by
  obtain ⟨i, hi, hp⟩ := bind_ok.mp h
  cases hp
  obtain ⟨hlt, rfl⟩ := int64_ok hi
  refine ⟨⟨_, (SelectProtocolOffers.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨zero_le hlt, rfl⟩
  · simp only [offerOfRow, natOf_ofNat _ _ hlt, dataOfText?_dataToText]
    rfl

/-- Inserted release parameters yield a valid row decoding to the unit at its position. -/
theorem releaseOfRow_releaseParams {seq : Nat} {unit : UnitId}
    {p : InsertProtocolRelease.Params} (h : releaseParams seq unit = .ok p) :
    ∃ r : SelectProtocolReleases.Row, r.val = ⟨p.seq, p.unitId⟩ ∧
      releaseOfRow r = .ok (seq, unit) := by
  obtain ⟨i, hi, hp⟩ := bind_ok.mp h
  cases hp
  obtain ⟨hlt, rfl⟩ := int64_ok hi
  refine ⟨⟨_, (SelectProtocolReleases.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨zero_le hlt, rfl⟩
  · simp only [releaseOfRow, natOf_ofNat _ _ hlt]
    rfl

/-- Inserted study parameters yield a valid row decoding to the study, its source start
and its pause flag. -/
theorem metaOfRow_metaParams {id : StudyId} {sourceStart : Nat} {paused : Bool}
    {p : InsertProtocolStudy.Params} (h : metaParams id sourceStart paused = .ok p) :
    ∃ r : SelectProtocolStudies.Row, r.val = ⟨p.studyId, p.sourceStart, p.paused⟩ ∧
      metaOfRow r = .ok (id, sourceStart, paused) := by
  obtain ⟨i, hi, hp⟩ := bind_ok.mp h
  cases hp
  obtain ⟨hlt, rfl⟩ := int64_ok hi
  refine ⟨⟨_, (SelectProtocolStudies.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨zero_le hlt, rfl⟩
  · simp only [metaOfRow, natOf_ofNat _ _ hlt]
    rfl

private theorem allocation_ok {id : StudyId} {ordinal : Nat} {a : AllocationRecord}
    {p : InsertProtocolAllocation.Params} (h : allocationParams id ordinal a = .ok p) :
    ordinal < 2 ^ 63 ∧ a.sourceIdx < 2 ^ 63 ∧ a.allocationPrefix < 2 ^ 63 ∧
      a.deliveryCount < 2 ^ 63 ∧
      p = ⟨id.value, Int64.ofNat ordinal, a.offer.unit.value, Int64.ofNat a.sourceIdx,
        Int64.ofNat a.allocationPrefix, Int64.ofNat a.deliveryCount⟩ := by
  simp only [allocationParams, bind_ok] at h
  obtain ⟨_, eo, _, es, _, ep, _, ed, h⟩ := h
  cases h
  obtain ⟨ho, rfl⟩ := int64_ok eo
  obtain ⟨hs, rfl⟩ := int64_ok es
  obtain ⟨hp, rfl⟩ := int64_ok ep
  obtain ⟨hd, rfl⟩ := int64_ok ed
  exact ⟨ho, hs, hp, hd, rfl⟩

private theorem recordOf_ok (t : String) {a : AllocationRecord} (hs : a.sourceIdx < 2 ^ 63)
    (hp : a.allocationPrefix < 2 ^ 63) (hd : a.deliveryCount < 2 ^ 63) :
    recordOf t a.offer.unit.value (Int64.ofNat a.sourceIdx) (Int64.ofNat a.allocationPrefix)
      (Int64.ofNat a.deliveryCount) (dataToText a.offer.data) = .ok a := by
  simp only [recordOf, natOf_ofNat _ _ hs, natOf_ofNat _ _ hp, natOf_ofNat _ _ hd,
    dataOfText?_dataToText]
  rfl

/-- Inserted allocation parameters joined with the data of the offer yield a valid row
decoding to the allocation of the study at its ordinal. -/
theorem allocationOfRow_allocationParams {id : StudyId} {ordinal : Nat} {a : AllocationRecord}
    {p : InsertProtocolAllocation.Params} (h : allocationParams id ordinal a = .ok p) :
    ∃ r : SelectProtocolAllocations.Row,
      r.val = ⟨p.studyId, p.ordinal, p.unitId, p.sourceIdx, p.allocationPrefix,
        p.deliveryCount, dataToText a.offer.data⟩ ∧
      allocationOfRow r = .ok (id, ordinal, a) := by
  obtain ⟨ho, hs, hp, hd, rfl⟩ := allocation_ok h
  refine ⟨⟨_, (SelectProtocolAllocations.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨⟨zero_le ho, rfl⟩, ⟨zero_le hd, rfl⟩, zero_le hp, rfl⟩
  · simp only [allocationOfRow, natOf_ofNat _ _ ho, recordOf_ok _ hs hp hd]
    rfl

/-- Inserted registration commitment parameters yield a row decoding to the commitment. -/
theorem commitmentOfRow_registration {seq : Nat} {id : StudyId} {sourceStart ordinal : Nat}
    {p : InsertProtocolCommitment.Params}
    (h : commitmentParams seq id (.registration sourceStart) ordinal = .ok p) :
    ∃ r : SelectProtocolCommitments.Row,
      r.val = ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal,
        none, none, none, none, none⟩ ∧
      commitmentOfRow r = .ok (seq, id, .registration sourceStart) := by
  simp only [commitmentParams, bind_ok] at h
  obtain ⟨_, eq, _, es, h⟩ := h
  cases h
  obtain ⟨hq, rfl⟩ := int64_ok eq
  obtain ⟨hs, rfl⟩ := int64_ok es
  refine ⟨⟨_, (SelectProtocolCommitments.specializedPred_iff_validPred _).mp trivial⟩, rfl, ?_⟩
  simp only [commitmentOfRow, natOf_ofNat _ _ hq, natOf_ofNat _ _ hs]
  rfl

/-- Inserted allocation commitment parameters joined with the allocation at their ordinal
and the data of its offer yield a row decoding to the commitment; the ordinal they name is
the allocation's. -/
theorem commitmentOfRow_allocation {seq : Nat} {id : StudyId} {a : AllocationRecord}
    {ordinal : Nat} {p : InsertProtocolCommitment.Params} {q : InsertProtocolAllocation.Params}
    (h : commitmentParams seq id (.allocation a) ordinal = .ok p)
    (hq : allocationParams id ordinal a = .ok q) :
    ∃ r : SelectProtocolCommitments.Row,
      r.val = ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal,
        some q.unitId, some q.sourceIdx, some q.allocationPrefix, some q.deliveryCount,
        some (dataToText a.offer.data)⟩ ∧
      commitmentOfRow r = .ok (seq, id, .allocation a) ∧
      p.allocationOrdinal = some q.ordinal ∧ Codec.natOfInt64? q.ordinal = some ordinal := by
  obtain ⟨ho, hs, hp, hd, rfl⟩ := allocation_ok hq
  simp only [commitmentParams, bind_ok] at h
  obtain ⟨_, eq, _, eo, h⟩ := h
  cases h
  obtain ⟨hq, rfl⟩ := int64_ok eq
  obtain ⟨-, rfl⟩ := int64_ok eo
  refine ⟨⟨_, (SelectProtocolCommitments.specializedPred_iff_validPred _).mp trivial⟩, rfl, ?_,
    rfl, Codec.natOfInt64?_ofNat ho⟩
  simp only [commitmentOfRow, natOf_ofNat _ _ hq, recordOf_ok _ hs hp hd]
  rfl

/-- Inserted delivery parameters yield a valid row decoding to the delivery at its position. -/
theorem deliveryOfRow_deliveryParams {O : Type} {codec : OutcomeCodec O} {seq : Nat}
    {d : Delivery O} {p : InsertProtocolDelivery.Params}
    (h : deliveryParams codec seq d = .ok p) :
    ∃ r : SelectProtocolDeliveries.Row, r.val = ⟨p.seq, p.studyId, p.unitId, p.arm, p.outcome⟩ ∧
      deliveryOfRow codec r = .ok (seq, d) := by
  obtain ⟨i, hi, hp⟩ := bind_ok.mp h
  cases hp
  obtain ⟨hlt, rfl⟩ := int64_ok hi
  refine ⟨⟨_, (SelectProtocolDeliveries.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨zero_le hlt, rfl⟩
  · simp only [deliveryOfRow, natOf_ofNat _ _ hlt, codec.decode_encode, map_arm]
    rfl

end Savi.ProtocolStore
