import Test.SqlEmulator
import Savi.ProtocolStore.Soundness

/-!
# A relational emulator of the protocol's checked queries

The database of `Test.SqlEmulator` with the protocol tables of
`sql/migrations/0014_protocol.sql` beside the runtime's: tables of the
generated rows, each stored with the value it decodes to, in insertion
order. A select sorts its rows by the key of its `ORDER BY`, an insert adds
its row after the rows of its table whatever its key, refused unless the row
passes its checks, decodes and meets the keys of its relation. Tickets are
drawn from a raw tape that no program changes; a transaction that rolls back
restores the tables and keeps the tickets it drew consumed. The emulator
meets `ProtocolSqlContract`, so the contract is satisfiable, and the moves
of `runMoveWith` over it are protocol steps. Forward lemmas compute the
reply and the database of a move from the rows the database holds.
-/

open Savi Savi.Store Savi.Protocol Savi.ProtocolStore

namespace ProtocolEmulator

open SaviDb.Queries
open Emulator (Stored stored ordered place)

variable {O : Type}

/-- The tables, in insertion order, and the number of tickets drawn. -/
structure Db (codec : OutcomeCodec O) where
  /-- The tables of the runtime. -/
  rt : Emulator.Tables
  /-- `protocol_offers`. -/
  offers : List (Stored SelectProtocolOffers.Row (Nat × Offer) offerOfRow)
  /-- `protocol_releases`. -/
  releases : List (Stored SelectProtocolReleases.Row (Nat × UnitId) releaseOfRow)
  /-- `protocol_studies`. -/
  studies : List (Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow)
  /-- `protocol_allocations`, each row joined with the data of its offer. -/
  allocations : List
    (Stored SelectProtocolAllocations.Row (StudyId × Nat × AllocationRecord) allocationOfRow)
  /-- `protocol_commitments`, each row joined with its allocation and the data of its offer. -/
  commitments : List
    (Stored SelectProtocolCommitments.Row (Nat × StudyId × Commitment) commitmentOfRow)
  /-- `protocol_deliveries`. -/
  deliveries : List (Stored SelectProtocolDeliveries.Row (Nat × Delivery O) (deliveryOfRow codec))
  /-- The number of tickets drawn. -/
  drawn : Nat

/-- A state of the emulator: the database and the raw tape its tickets are drawn from. -/
structure State (codec : OutcomeCodec O) extends Db codec where
  /-- The tickets of successive draws. -/
  raw : Nat → Ticket

variable {codec : OutcomeCodec O}

/-- `ORDER BY source_idx` and `ORDER BY seq`: by the key of the row. -/
def bySeq {ρ β : Type} {decode : ρ → Except Store.Error (Nat × β)}
    (a b : Stored ρ (Nat × β) decode) : Bool :=
  decide (a.value.1 < b.value.1)

/-- `ORDER BY study_id`. -/
def byStudy (a b : Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow) : Bool :=
  decide (a.value.1.value < b.value.1.value)

/-- `ORDER BY a.study_id, a.ordinal`. -/
def byOrdinal
    (a b :
      Stored SelectProtocolAllocations.Row (StudyId × Nat × AllocationRecord) allocationOfRow) :
    Bool :=
  decide (a.value.1.value < b.value.1.value) ||
    (decide (a.value.1 = b.value.1) && decide (a.value.2.1 < b.value.2.1))

/-- The protocol tables the database holds, each relation in the order its select returns. -/
def Db.tables (d : Db codec) : Tables O where
  offers := (ordered bySeq d.offers).map (·.value)
  releases := (ordered bySeq d.releases).map (·.value)
  studies id :=
    ((ordered byStudy d.studies).find? fun x => decide (x.value.1 = id)).map (·.value.2)
  allocations id :=
    ((ordered byOrdinal d.allocations).filter fun x => decide (x.value.1 = id)).map (·.value.2)
  commitments := (ordered bySeq d.commitments).map (·.value)
  deliveries := (ordered bySeq d.deliveries).map (·.value)

/-- The protocol tables a state holds. -/
def tables (d : State codec) : Tables O := d.toDb.tables

/-- The entropy of a state: its raw tape and the number of tickets drawn from it. -/
def entropy (d : State codec) : Entropy := ⟨d.raw, d.drawn⟩

/-- A program of the emulator: from the raw tape and the database, its result and the
database after it. -/
def Emu (codec : OutcomeCodec O) (α : Type) : Type :=
  (Nat → Ticket) → Db codec → Except Store.Error α × Db codec

instance : Monad (Emu codec) where
  pure a := fun _ d => (.ok a, d)
  bind x k := fun raw d =>
    match x raw d with
    | (.ok a, d') => k a raw d'
    | (.error e, d') => (.error e, d')

instance : MonadExcept Store.Error (Emu codec) where
  throw e := fun _ d => (.error e, d)
  tryCatch x handle := fun raw d =>
    match x raw d with
    | (.ok a, d') => (.ok a, d')
    | (.error e, d') => handle e raw d'

instance : TicketSource (Emu codec) where
  draw := fun raw d => (.ok (raw d.drawn), { d with drawn := d.drawn + 1 })

/-- A program of the emulator of the runtime's queries on the runtime's tables. -/
def lift {α : Type} (x : Emulator.Emu α) : Emu codec α := fun _ d =>
  ((x d.rt).1, { d with rt := (x d.rt).2 })

/-- The queries of the runtime: those of `Emulator.session` on the runtime's tables. -/
def runtime : SqlSession (Emu codec) where
  selectStudy p := lift (Emulator.session.selectStudy p)
  lockStudy p := lift (Emulator.session.lockStudy p)
  selectEnrollments p := lift (Emulator.session.selectEnrollments p)
  selectScores p := lift (Emulator.session.selectScores p)
  selectAdmissions p := lift (Emulator.session.selectAdmissions p)
  selectExclusions p := lift (Emulator.session.selectExclusions p)
  selectEvaluations p := lift (Emulator.session.selectEvaluations p)
  selectEvaluationComponents p := lift (Emulator.session.selectEvaluationComponents p)
  selectVerdicts p := lift (Emulator.session.selectVerdicts p)
  selectBudget p := lift (Emulator.session.selectBudget p)
  lockBudget p := lift (Emulator.session.lockBudget p)
  selectAccountCharges p := lift (Emulator.session.selectAccountCharges p)
  selectEvaluationId p := lift (Emulator.session.selectEvaluationId p)
  insertStudy p := lift (Emulator.session.insertStudy p)
  insertCharge p := lift (Emulator.session.insertCharge p)
  insertEnrollment p := lift (Emulator.session.insertEnrollment p)
  insertScore p := lift (Emulator.session.insertScore p)
  insertAdmission p := lift (Emulator.session.insertAdmission p)
  insertExclusion p := lift (Emulator.session.insertExclusion p)
  insertEvaluation p := lift (Emulator.session.insertEvaluation p)
  insertEvaluationComponent p := lift (Emulator.session.insertEvaluationComponent p)
  insertVerdict p := lift (Emulator.session.insertVerdict p)
  markTerminal p := lift (Emulator.session.markTerminal p)

/-- An insert of a row that passes its checks, decodes and meets the keys of its relation
(`permits`): refused with the name of the constraint otherwise. -/
def insert {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    (decode : { d // valid d } → Except Store.Error α) (data : δ)
    (permits : Stored { d // valid d } α decode → Db codec → Option String)
    (add : Stored { d // valid d } α decode → Db codec → Db codec) :
    Emu codec Pgx.Typed.CommandResult :=
  fun _ d =>
    match stored decode data with
    | .ok s =>
      match permits s d with
      | none => (.ok ⟨"INSERT 0 1"⟩, add s d)
      | some constraint => (.error (.writeRefused constraint), d)
    | .error e => (.error e, d)

/-- The first constraint that fails, when one does. -/
def firstFailing : List (Bool × String) → Option String
  | [] => none
  | (ok, name) :: rest => if ok then firstFailing rest else some name

/-- The study row with its pause flag set. -/
def paused (flag : Bool) (s : Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow) :
    Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow where
  row := ⟨{ s.row.val with paused := flag },
    (SelectProtocolStudies.specializedPred_iff_validPred _).mp
      ((SelectProtocolStudies.specializedPred_iff_validPred s.row.val).mpr s.row.property)⟩
  value := (s.value.1, s.value.2.1, flag)
  decodes := by
    have h := s.decodes
    unfold metaOfRow at h ⊢
    cases hn : natOf "protocol_studies" "source_start" s.row.val.sourceStart with
    | error e => rw [hn] at h; cases h
    | ok n =>
      rw [hn] at h
      have hv : s.value = (⟨s.row.val.studyId⟩, n, s.row.val.paused) := (Except.ok.inj h).symm
      rw [hv]
      rfl

/-- The joined columns of the allocation a commitment names: none for a registration. -/
structure Joined where
  /-- `a.unit_id`. -/
  unitId : Option String := none
  /-- `a.source_idx`. -/
  sourceIdx : Option Int64 := none
  /-- `a.allocation_prefix`. -/
  allocationPrefix : Option Int64 := none
  /-- `a.delivery_count`. -/
  deliveryCount : Option Int64 := none
  /-- `o.data`. -/
  data : Option String := none

/-- The joined columns of a commitment, by the trigger `protocol_commitments_kind`: none for
a registration, which records its source cursor alone; for an allocation, which records its
ordinal alone, those of the one allocation of its study at that ordinal, refused by the foreign
key `protocol_commitments_allocation_fkey` when its study stores no allocation there. -/
def joinedOf (d : Db codec) (p : InsertProtocolCommitment.Params) : Except Store.Error Joined :=
  match p.kind, p.sourceStart, p.allocationOrdinal with
  | "registration", some _, none => .ok {}
  | "allocation", none, some ordinal =>
    match Codec.natOfInt64? ordinal with
    | none => .error (.writeRefused "protocol_commitments_kind")
    | some k =>
      match d.allocations.filter fun a => a.value.1 == ⟨p.studyId⟩ && a.value.2.1 == k with
      | [a] =>
        .ok ⟨some a.row.val.unitId, some a.row.val.sourceIdx, some a.row.val.allocationPrefix,
          some a.row.val.deliveryCount, some a.row.val.data⟩
      | _ => .error (.writeRefused "protocol_commitments_allocation_fkey")
  | _, _, _ => .error (.writeRefused "protocol_commitments_kind")

/-- The queries. A select returns the rows of its table sorted by the key of its `ORDER BY`:
offers by source index, releases, commitments and deliveries by position, studies by identity,
allocations by study and ordinal. An insert adds the row its parameters make after the rows of
its table, whatever its key, refused unless the row passes its checks, decodes and meets the
keys of its relation: its primary key and its unique keys, and the rows its foreign keys name.
An allocation is stored joined with the data of the one offer at its source index and a
commitment with the one allocation of its study at the ordinal it names, as
`select_protocol_allocations.sql` and `select_protocol_commitments.sql` return them; the
tables they join are appended to and never updated. A study row is refused while an allocation
names its study, which the foreign key of `protocol_allocations` rules out.
`update_protocol_paused.sql` sets the flag of the study's row. -/
def session : ProtocolSqlSession (Emu codec) where
  toSqlSession := runtime
  lockProtocol _ := fun _ d =>
    (.ok (if h : LockProtocol.ValidPred ⟨1⟩ then some ⟨⟨1⟩, h⟩ else none), d)
  selectProtocolOffers _ := fun _ d =>
    (.ok ((ordered bySeq d.offers).map (·.row)).toArray, d)
  selectProtocolReleases _ := fun _ d =>
    (.ok ((ordered bySeq d.releases).map (·.row)).toArray, d)
  selectProtocolStudies _ := fun _ d =>
    (.ok ((ordered byStudy d.studies).map (·.row)).toArray, d)
  selectProtocolAllocations _ := fun _ d =>
    (.ok ((ordered byOrdinal d.allocations).map (·.row)).toArray, d)
  selectProtocolCommitments _ := fun _ d =>
    (.ok ((ordered bySeq d.commitments).map (·.row)).toArray, d)
  selectProtocolDeliveries _ := fun _ d =>
    (.ok ((ordered bySeq d.deliveries).map (·.row)).toArray, d)
  insertProtocolOffer p :=
    insert offerOfRow ⟨p.sourceIdx, p.unitId, p.data⟩
      (fun s d => firstFailing
        [(d.offers.all fun y => y.value.1 != s.value.1, "protocol_offers_pkey"),
          (d.offers.all fun y => y.value.2.unit != s.value.2.unit, "protocol_offers_unit_id_key")])
      fun s d => { d with offers := d.offers ++ [s] }
  insertProtocolRelease p :=
    insert releaseOfRow ⟨p.seq, p.unitId⟩
      (fun s d => firstFailing
        [(d.releases.all fun y => y.value.1 != s.value.1, "protocol_releases_pkey"),
          (d.releases.all fun y => y.value.2 != s.value.2, "protocol_releases_unit_id_key")])
      fun s d => { d with releases := d.releases ++ [s] }
  insertProtocolStudy p :=
    insert metaOfRow ⟨p.studyId, p.sourceStart, p.paused⟩
      (fun s d => firstFailing
        [(d.studies.all fun y => y.value.1 != s.value.1, "protocol_studies_pkey"),
          (d.rt.studies.any fun y => y.value.id == s.value.1, "protocol_studies_study_id_fkey"),
          (d.allocations.all fun y => y.value.1 != s.value.1,
            "protocol_allocations_study_id_fkey")])
      fun s d => { d with studies := d.studies ++ [s] }
  updateProtocolPaused p := fun _ d =>
    if d.studies.any fun y => y.value.1 == ⟨p.studyId⟩ then
      (.ok ⟨"UPDATE 1"⟩, { d with studies := d.studies.map fun y =>
        if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y })
    else (.ok ⟨"UPDATE 0"⟩, d)
  insertProtocolAllocation p := fun raw d =>
    match natOf "protocol_allocations" "source_idx" p.sourceIdx with
    | .error e => (.error e, d)
    | .ok idx =>
      match d.offers.filter fun o => o.value.1 == idx with
      | [o] =>
        insert allocationOfRow
          ⟨p.studyId, p.ordinal, p.unitId, p.sourceIdx, p.allocationPrefix, p.deliveryCount,
            o.row.val.data⟩
          (fun s d => firstFailing
            [(d.allocations.all fun y => !(y.value.1 == s.value.1 && y.value.2.1 == s.value.2.1),
                "protocol_allocations_pkey"),
              (d.allocations.all fun y =>
                  !(y.value.1 == s.value.1 && y.value.2.2.offer.unit == s.value.2.2.offer.unit),
                "protocol_allocations_study_id_unit_id_key"),
              (d.studies.any fun y => y.value.1 == s.value.1,
                "protocol_allocations_study_id_fkey")])
          (fun s d => { d with allocations := d.allocations ++ [s] }) raw d
      | _ => (.error (.writeRefused "protocol_allocations_source_idx_fkey"), d)
  insertProtocolCommitment p := fun raw d =>
    match joinedOf d p with
    | .error e => (.error e, d)
    | .ok j =>
      insert commitmentOfRow
        ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal, j.unitId,
          j.sourceIdx, j.allocationPrefix, j.deliveryCount, j.data⟩
        (fun s d => firstFailing
          [(d.commitments.all fun y => y.value.1 != s.value.1, "protocol_commitments_pkey"),
            (d.studies.any fun y => y.value.1 == s.value.2.1,
              "protocol_commitments_study_id_fkey")])
        (fun s d => { d with commitments := d.commitments ++ [s] }) raw d
  insertProtocolDelivery p :=
    insert (deliveryOfRow codec) ⟨p.seq, p.studyId, p.unitId, p.arm, p.outcome⟩
      (fun s d => firstFailing
        [(d.deliveries.all fun y => y.value.1 != s.value.1, "protocol_deliveries_pkey"),
          (d.deliveries.all fun y =>
              !(y.value.2.study == s.value.2.study && y.value.2.unit == s.value.2.unit &&
                y.value.2.arm == s.value.2.arm),
            "protocol_deliveries_study_id_unit_id_arm_key"),
          (d.rt.studies.any fun y => y.value.id == s.value.2.study,
            "protocol_deliveries_study_id_fkey")])
      fun s d => { d with deliveries := d.deliveries ++ [s] }

/-- The backend: one session. A read-only transaction discards what its body wrote. A writing
transaction keeps what its body wrote when the body returns and discards it otherwise. The
tickets a body drew stay drawn. -/
def backend : ProtocolSqlBackend (Emu codec) where
  Session := Unit
  ops := fun _ => session
  transact readOnly body := fun raw d =>
    match body () raw d with
    | (.ok a, d') => if readOnly then (.ok a, { d with drawn := d'.drawn }) else (.ok a, d')
    | (.error e, d') => (.error e, { d with drawn := d'.drawn })

/-- The run of a program from a state: its result and the state after it, on the same tape. -/
def run {α : Type} (x : Emu codec α) (d : State codec) : Except Store.Error α × State codec :=
  ((x d.raw d.toDb).1, { toDb := (x d.raw d.toDb).2, raw := d.raw })

/-- The emulator as a storage backend: a run is the evaluation of the program on the tape of
the state, which it leaves as it is. -/
def storage : Storage (Emu codec) Store.Error where
  State := State codec
  view := fun d => d.rt.view
  key := id
  Runs x d r d' := x d.raw d.toDb = (r, d'.toDb) ∧ d'.raw = d.raw

/-- `run` is a run of the storage backend. -/
theorem run_runs {α : Type} (x : Emu codec α) (d : State codec) :
    (storage (codec := codec)).Runs x d (run x d).1 (run x d).2 :=
  ⟨rfl, rfl⟩

/-- The state of the given budgets, no other row and no ticket drawn, on a raw tape. -/
def initial (codec : OutcomeCodec O) (budgets : List ErrorBudget) (raw : Nat → Ticket) :
    Except Store.Error (State codec) :=
  (Emulator.tables budgets).map fun rt =>
    { rt, offers := [], releases := [], studies := [], allocations := [], commitments := [],
      deliveries := [], drawn := 0, raw }

/-! The emulator meets the contract. -/

private theorem bind_ok {α β : Type} {x : Except Store.Error α} {f : α → Except Store.Error β}
    {b : β} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem natOf_ok {t c : String} {i : Int64} {n : Nat} :
    natOf t c i = .ok n ↔ Codec.natOfInt64? i = some n := by
  unfold natOf
  cases Codec.natOfInt64? i <;> simp

/-- The record of joined columns does not depend on the table its failures name. -/
private theorem recordOf_table {t t' u : String} {si ap dc : Int64} {data : String}
    {a : AllocationRecord} (h : recordOf t u si ap dc data = .ok a) :
    recordOf t' u si ap dc data = .ok a := by
  simp only [recordOf, bind_ok] at h ⊢
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, h⟩ := h
  exact ⟨a1, natOf_ok.mpr (natOf_ok.mp h1), a2, natOf_ok.mpr (natOf_ok.mp h2), a3,
    natOf_ok.mpr (natOf_ok.mp h3), a4, h4, h⟩

private theorem offer_inv {r : SelectProtocolOffers.Row} {v : Nat × Offer}
    (h : offerOfRow r = .ok v) : dataOfText? r.val.data = .ok v.2.data := by
  simp only [offerOfRow, bind_ok] at h
  obtain ⟨n, -, data, hd, h⟩ := h
  cases h
  exact hd

private theorem allocation_inv {r : SelectProtocolAllocations.Row}
    {x : StudyId × Nat × AllocationRecord} (h : allocationOfRow r = .ok x) :
    natOf "protocol_allocations" "source_idx" r.val.sourceIdx = .ok x.2.2.sourceIdx ∧
      dataOfText? r.val.data = .ok x.2.2.offer.data ∧
      recordOf "protocol_allocations" r.val.unitId r.val.sourceIdx r.val.allocationPrefix
        r.val.deliveryCount r.val.data = .ok x.2.2 := by
  simp only [allocationOfRow, bind_ok] at h
  obtain ⟨n, -, a, ha, h⟩ := h
  cases h
  have ha' := ha
  simp only [recordOf, bind_ok] at ha'
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, h⟩ := ha'
  cases h
  exact ⟨h1, h4, ha⟩

/-- An allocation row decodes through the data of its offer. -/
private theorem allocationOfRow_congr {r r' : SelectProtocolAllocations.Row}
    (h₁ : r.val.studyId = r'.val.studyId) (h₂ : r.val.ordinal = r'.val.ordinal)
    (h₃ : r.val.unitId = r'.val.unitId) (h₄ : r.val.sourceIdx = r'.val.sourceIdx)
    (h₅ : r.val.allocationPrefix = r'.val.allocationPrefix)
    (h₆ : r.val.deliveryCount = r'.val.deliveryCount)
    (hd : dataOfText? r.val.data = dataOfText? r'.val.data) :
    allocationOfRow r = allocationOfRow r' := by
  unfold allocationOfRow recordOf
  rw [h₁, h₂, h₃, h₄, h₅, h₆, hd]

/-- A registration commitment decodes from its position, study and source start alone. -/
private theorem commitment_registration {r : SelectProtocolCommitments.Row} {q ss : Int64}
    {i : String} (hq : r.val.seq = some q) (hi : r.val.studyId = some i)
    (hk : r.val.kind = some "registration") (hs : r.val.sourceStart = some ss) :
    commitmentOfRow r = (do
      let n ← natOf "protocol_commitments" "seq" q
      let m ← natOf "protocol_commitments" "source_start" ss
      pure (n, ⟨i⟩, .registration m)) := by
  unfold commitmentOfRow
  simp only [hq, hi, hk, hs]

/-- An allocation commitment decodes from its position, its study and its joined columns. -/
private theorem commitment_allocation {r : SelectProtocolCommitments.Row} {q : Int64} {i : String}
    (hq : r.val.seq = some q) (hi : r.val.studyId = some i)
    (hk : r.val.kind = some "allocation") {x : Nat × StudyId × Commitment}
    (h : commitmentOfRow r = .ok x) :
    ∃ u si ap dc data a, r.val.unitId = some u ∧ r.val.sourceIdx = some si ∧
      r.val.allocationPrefix = some ap ∧ r.val.deliveryCount = some dc ∧ r.val.data = some data ∧
      recordOf "protocol_commitments" u si ap dc data = .ok a ∧
      natOf "protocol_commitments" "seq" q = .ok x.1 ∧ x.2 = (⟨i⟩, .allocation a) := by
  obtain ⟨⟨seq, sid, kind, ss, ao, u, si, ap, dc, data⟩, hv⟩ := r
  simp only at hq hi hk
  subst hq hi hk
  unfold commitmentOfRow at h
  simp only [bind_ok] at h
  obtain ⟨n, hn, h⟩ := h
  split at h
  · exact absurd ‹some "allocation" = some "registration"› (by decide)
  · obtain ⟨a, ha, h⟩ := bind_ok.mp h
    cases h
    exact ⟨_, _, _, _, _, a, rfl, rfl, rfl, rfl, rfl, ha, hn, rfl⟩
  · cases h

/-! The order of the rows. -/

private theorem find?_place_neg {α : Type} {before : α → α → Bool} {p : α → Bool} {x : α}
    (hx : p x = false) : ∀ l : List α, (place before x l).find? p = l.find? p
  | [] => by simp [place, hx]
  | y :: l => by
    unfold place
    split
    · simp [List.find?_cons, hx]
    · rw [List.find?_cons, List.find?_cons, find?_place_neg hx l]

private theorem find?_place_new {α : Type} {before : α → α → Bool} {p : α → Bool} {x : α}
    (hx : p x = true) : ∀ l : List α, l.find? p = none → (place before x l).find? p = some x
  | [], _ => by simp [place, hx]
  | y :: l, h => by
    have hy : p y = false := by
      cases hy : p y
      · rfl
      · simp [hy] at h
    have hl : l.find? p = none := by simpa [List.find?_cons, hy] using h
    unfold place
    split
    · simp [hx]
    · simp only [List.find?_cons, hy]
      exact find?_place_new hx l hl

private theorem filter_place_neg {α : Type} {before : α → α → Bool} {p : α → Bool} {x : α}
    (hx : p x = false) : ∀ l : List α, (place before x l).filter p = l.filter p
  | [] => by simp [place, hx]
  | y :: l => by
    unfold place
    split
    · simp [List.filter_cons, hx]
    · rw [List.filter_cons, List.filter_cons, filter_place_neg hx l]

/-- No row sorts before a row that precedes it. -/
private def Sorted {α : Type} (before : α → α → Bool) (l : List α) : Prop :=
  l.Pairwise fun a b => before b a = false

private theorem sorted_place {α : Type} {before : α → α → Bool}
    (asymm : ∀ a b, before a b = true → before b a = false)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true) (x : α) :
    ∀ l : List α, Sorted before l → Sorted before (place before x l)
  | [], _ => List.pairwise_singleton _ _
  | y :: l, h => by
    obtain ⟨hy, hl⟩ := List.pairwise_cons.mp h
    unfold place
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact asymm _ _ hxy
      · cases hzx : before z x
        · rfl
        · have hzy := hy z hz
          rw [trans z x y hzx hxy] at hzy
          cases hzy
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, sorted_place asymm trans x l hl⟩
      rcases Emulator.mem_place.mp hz with rfl | hz
      · simpa using hxy
      · exact hy z hz

private theorem sorted_ordered {α : Type} {before : α → α → Bool}
    (asymm : ∀ a b, before a b = true → before b a = false)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true) (l : List α) :
    Sorted before (ordered before l) := by
  have step : ∀ (l acc : List α), Sorted before acc →
      Sorted before (l.foldl (fun sorted x => place before x sorted) acc) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun acc h => ih _ (sorted_place asymm trans x acc h)
  exact step l [] List.Pairwise.nil

/-- Among sorted rows, a row that every kept row sorts before is placed last of the rows
kept. -/
private theorem filter_place_last {α : Type} {before : α → α → Bool} {p : α → Bool} {x : α}
    (asymm : ∀ a b, before a b = true → before b a = false)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (hx : p x = true) :
    ∀ l : List α, Sorted before l → (∀ z ∈ l, p z = true → before z x = true) →
      (place before x l).filter p = l.filter p ++ [x]
  | [], _, _ => by simp [place, hx]
  | y :: l, hs, h => by
    obtain ⟨hy, hl⟩ := List.pairwise_cons.mp hs
    unfold place
    split
    · rename_i hxy
      have hnone : (y :: l).filter p = [] := by
        refine List.filter_eq_nil_iff.mpr fun z hz hpz => ?_
        have hzx := h z hz hpz
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [asymm _ _ hxy] at hzx
          cases hzx
        · have hzy := hy z hz
          rw [trans z x y hzx hxy] at hzy
          cases hzy
      rw [List.filter_cons, hx, hnone]
      rfl
    · rw [List.filter_cons, List.filter_cons,
        filter_place_last asymm trans hx l hl fun z hz => h z (List.mem_cons_of_mem _ hz)]
      split <;> rfl

private theorem place_map {α : Type} {before : α → α → Bool} {f : α → α}
    (hf : ∀ a b, before (f a) (f b) = before a b) (x : α) :
    ∀ l : List α, place before (f x) (l.map f) = (place before x l).map f
  | [] => rfl
  | y :: l => by
    rw [List.map_cons, place, place, hf]
    split
    · rfl
    · rw [List.map_cons, place_map hf x l]

/-- Sorting commutes with a change of the rows that keeps their order. -/
private theorem ordered_map {α : Type} {before : α → α → Bool} {f : α → α}
    (hf : ∀ a b, before (f a) (f b) = before a b) (l : List α) :
    ordered before (l.map f) = (ordered before l).map f := by
  have step : ∀ (l acc : List α),
      (l.map f).foldl (fun sorted x => place before x sorted) (acc.map f) =
        (l.foldl (fun sorted x => place before x sorted) acc).map f := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, place_map hf, ih]
  exact step l []

/-- A row whose key lies beyond the keys stored is read back last. -/
private theorem seq_last {ρ β : Type} {decode : ρ → Except Store.Error (Nat × β)}
    {l : List (Stored ρ (Nat × β) decode)} {r : Stored ρ (Nat × β) decode}
    (h : ∀ y ∈ (ordered bySeq l).map (·.value), y.1 < r.value.1) :
    (ordered bySeq (l ++ [r])).map (·.value) = (ordered bySeq l).map (·.value) ++ [r.value] := by
  rw [Emulator.ordered_last, List.map_append]
  · rfl
  · intro y hy
    have := h y.value (List.mem_map_of_mem (Emulator.mem_ordered.mpr hy))
    exact decide_eq_false (Nat.lt_asymm this)

private theorem byOrdinal_asymm
    (a b : Stored SelectProtocolAllocations.Row (StudyId × Nat × AllocationRecord) allocationOfRow)
    (h : byOrdinal a b = true) : byOrdinal b a = false := by
  simp only [byOrdinal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [byOrdinal, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with h | ⟨h, hn⟩
  · exact ⟨String.lt_asymm h, Or.inl fun he => String.lt_irrefl _ (he ▸ h)⟩
  · exact ⟨fun hlt => String.lt_irrefl _ (h ▸ hlt), Or.inr (Nat.lt_asymm hn)⟩

private theorem byOrdinal_trans
    (a b c :
      Stored SelectProtocolAllocations.Row (StudyId × Nat × AllocationRecord) allocationOfRow)
    (hab : byOrdinal a b = true) (hbc : byOrdinal b c = true) : byOrdinal a c = true := by
  simp only [byOrdinal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with hab | ⟨hab, hn⟩ <;> rcases hbc with hbc | ⟨hbc, hm⟩
  · exact Or.inl (String.lt_trans hab hbc)
  · exact Or.inl (hbc ▸ hab)
  · exact Or.inl (hab ▸ hbc)
  · exact Or.inr ⟨hab.trans hbc, Nat.lt_trans hn hm⟩

/-! Runs. -/

private theorem tables_ext {t u : Tables O} (h₁ : t.offers = u.offers)
    (h₂ : t.releases = u.releases) (h₃ : ∀ id, t.studies id = u.studies id)
    (h₄ : ∀ id, t.allocations id = u.allocations id) (h₅ : t.commitments = u.commitments)
    (h₆ : t.deliveries = u.deliveries) : t = u := by
  cases t
  cases u
  simp only [Tables.mk.injEq]
  exact ⟨h₁, h₂, funext h₃, funext h₄, h₅, h₆⟩

private theorem state_eq {d d' : State codec} (h : d'.toDb = d.toDb) (hraw : d'.raw = d.raw) :
    d' = d := by
  cases d
  cases d'
  simp only [State.mk.injEq]
  exact ⟨h, hraw⟩

/-- A run that leaves the database as it is leaves the state as it is. -/
private theorem same_of_run {α : Type} {x : Emu codec α} {a : α} {d d' : State codec}
    {r : Except Store.Error α} (hx : x d.raw d.toDb = (.ok a, d.toDb))
    (h : (storage (codec := codec)).Runs x d r d') : r = .ok a ∧ d' = d := by
  obtain ⟨h, hraw⟩ := h
  rw [hx] at h
  exact ⟨(Prod.mk.inj h).1.symm, state_eq (Prod.mk.inj h).2.symm hraw⟩

/-- A run that changes the protocol tables alone keeps the store and the entropy. -/
private theorem keeps_of_db {d d' : State codec} {db : Db codec} (hdb : d'.toDb = db)
    (hraw : d'.raw = d.raw) (hrt : db.rt = d.rt) (hdrawn : db.drawn = d.drawn) :
    (storage (codec := codec)).view d' = (storage (codec := codec)).view d ∧
      entropy d' = entropy d := by
  refine ⟨?_, ?_⟩
  · show d'.toDb.rt.view = d.rt.view
    rw [hdb, hrt]
  · show Entropy.mk d'.raw d'.toDb.drawn = Entropy.mk d.raw d.drawn
    rw [hraw, hdb, hdrawn]

private theorem lift_run {α : Type} {x : Emulator.Emu α} {d d' : State codec}
    {r : Except Store.Error α} (h : (storage (codec := codec)).Runs (lift x) d r d') :
    x d.rt = (r, d'.rt) ∧ tables d' = tables d ∧ entropy d' = entropy d := by
  obtain ⟨h, hraw⟩ := h
  have hr : (x d.rt).1 = r := (Prod.mk.inj h).1
  have hdb : d'.toDb = { d.toDb with rt := (x d.rt).2 } := (Prod.mk.inj h).2.symm
  refine ⟨Prod.ext hr ?_, ?_, ?_⟩
  · show (x d.rt).2 = d'.toDb.rt
    rw [hdb]
  · show d'.toDb.tables = d.toDb.tables
    rw [hdb]
    rfl
  · show Entropy.mk d'.raw d'.toDb.drawn = Entropy.mk d.raw d.drawn
    rw [hraw, hdb]

private theorem insert_run {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {permits : Stored { d // valid d } α decode → Db codec → Option String}
    {add : Stored { d // valid d } α decode → Db codec → Db codec} {raw : Nat → Ticket}
    {d d' : Db codec} {c : Pgx.Typed.CommandResult}
    (h : insert decode data permits add raw d = (.ok c, d')) :
    ∃ s, stored decode data = .ok s ∧ permits s d = none ∧ d' = add s d := by
  unfold insert at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hperm
      exact ⟨s, hs, hperm, (Prod.mk.inj h).2.symm⟩
    · cases (Prod.mk.inj h).1
  · cases (Prod.mk.inj h).1

private theorem firstFailing_none : ∀ {l : List (Bool × String)}, firstFailing l = none →
    ∀ c ∈ l, c.1 = true
  | [], _, _, hc => nomatch hc
  | (ok, name) :: rest, h, c, hc => by
    unfold firstFailing at h
    cases ok
    · cases h
    · rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      · exact firstFailing_none h c hc

/-- The decoded rows of a select of stored rows are their values. -/
private theorem select_ok {ρ α : Type} {decode : ρ → Except Store.Error α}
    (l : List (Stored ρ α decode)) {xs : List α}
    (h : ((l.map (·.row)).toArray).toList.mapM decode = .ok xs) : xs = l.map (·.value) := by
  have h' : (l.map fun x => x.row).mapM decode = .ok xs := h
  rw [Emulator.mapM_rows] at h'
  exact (Except.ok.inj h').symm

private theorem joinedOf_ok {d : Db codec} {p : InsertProtocolCommitment.Params} {j : Joined}
    (h : joinedOf d p = .ok j) :
    (p.kind = "registration" ∧ (∃ ss, p.sourceStart = some ss) ∧ p.allocationOrdinal = none ∧
        j = {}) ∨
      (p.kind = "allocation" ∧ p.sourceStart = none ∧ ∃ ordinal k a,
        p.allocationOrdinal = some ordinal ∧ Codec.natOfInt64? ordinal = some k ∧
        (d.allocations.filter fun a => a.value.1 == ⟨p.studyId⟩ && a.value.2.1 == k) = [a] ∧
        j = ⟨some a.row.val.unitId, some a.row.val.sourceIdx, some a.row.val.allocationPrefix,
          some a.row.val.deliveryCount, some a.row.val.data⟩) := by
  unfold joinedOf at h
  split at h
  · rename_i ss hk hs ho
    exact Or.inl ⟨hk, ⟨ss, hs⟩, ho, (Except.ok.inj h).symm⟩
  · rename_i ordinal hk hs ho
    split at h
    · cases h
    · rename_i k hk'
      split at h
      · rename_i a ha
        exact Or.inr ⟨hk, hs, ordinal, k, a, ho, hk', ha, (Except.ok.inj h).symm⟩
      · cases h
  · cases h

/-- The emulator meets the per-query contract of the store: its runtime queries are those of
`Emulator.session` on the runtime's tables. -/
theorem runtimeContract :
    SqlContract (storage (codec := codec)) (backend (codec := codec)).toSqlBackend where
  runPure := fun a d r d' h => by
    obtain ⟨rfl, rfl⟩ := same_of_run (x := (pure a : Emu codec _)) rfl h
    exact ⟨rfl, rfl⟩
  runBind := fun x f d r d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (match x d.raw d.toDb with
      | (.ok a, d₁) => f a d.raw d₁
      | (.error e, d₁) => (.error e, d₁)) = (r, d'.toDb) := h
    cases hx : x d.raw d.toDb with
    | mk r₁ d₁ =>
      rw [hx] at h
      cases r₁ with
      | ok a => exact Or.inl ⟨a, ⟨d₁, d.raw⟩, ⟨hx, rfl⟩, h, hraw⟩
      | error e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨e, ⟨hx, hraw⟩, rfl⟩
  runThrow := fun e d r d' h a hr => by
    have h : (Except.error e, d.toDb) = (r, d'.toDb) := h.1
    rw [hr] at h
    cases (Prod.mk.inj h).1
  runDraw := fun d r d' h => by
    have h : (Except.ok (d.raw d.drawn), { d.toDb with drawn := d.drawn + 1 }) = (r, d'.toDb) := h.1
    show d'.toDb.rt.view = d.rt.view
    rw [← (Prod.mk.inj h).2]
  snapshot := fun body d r d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (match body () d.raw d.toDb with
      | (.ok a, d₁) => (Except.ok a, { d.toDb with drawn := d₁.drawn })
      | (.error e, d₁) => (.error e, { d.toDb with drawn := d₁.drawn })) = (r, d'.toDb) := h
    cases hx : body () d.raw d.toDb with
    | mk r₁ d₁ =>
      rw [hx] at h
      cases r₁ with
      | ok a =>
        obtain ⟨rfl, hdb⟩ := Prod.mk.inj h
        refine ⟨by show d'.toDb.rt.view = d.rt.view; rw [← hdb], fun b hb => ?_⟩
        cases hb
        exact ⟨(), ⟨d₁, d.raw⟩, hx, rfl⟩
      | error e =>
        obtain ⟨rfl, hdb⟩ := Prod.mk.inj h
        exact ⟨by show d'.toDb.rt.view = d.rt.view; rw [← hdb], fun b hb => nomatch hb⟩
  commit := fun body d r d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (match body () d.raw d.toDb with
      | (.ok a, d₁) => (Except.ok a, d₁)
      | (.error e, d₁) => (.error e, { d.toDb with drawn := d₁.drawn })) = (r, d'.toDb) := h
    cases hx : body () d.raw d.toDb with
    | mk r₁ d₁ =>
      rw [hx] at h
      cases r₁ with
      | ok a =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨(), a, ⟨hx, hraw⟩, fun b hb => (Except.ok.inj hb).symm⟩
      | error e =>
        obtain ⟨rfl, hdb⟩ := Prod.mk.inj h
        exact Or.inl ⟨by show d'.toDb.rt.view = d.rt.view; rw [← hdb], fun a ha => nomatch ha⟩
  selectStudy := fun _ p d row d' h =>
    Emulator.contract.selectStudy () p d.rt row d'.rt (lift_run h).1
  lockStudy := fun _ p d row d' h =>
    Emulator.contract.lockStudy () p d.rt row d'.rt (lift_run h).1
  selectEnrollments := fun _ p d rows d' h =>
    Emulator.contract.selectEnrollments () p d.rt rows d'.rt (lift_run h).1
  selectScores := fun _ p d rows d' h =>
    Emulator.contract.selectScores () p d.rt rows d'.rt (lift_run h).1
  selectAdmissions := fun _ p d rows d' h =>
    Emulator.contract.selectAdmissions () p d.rt rows d'.rt (lift_run h).1
  selectExclusions := fun _ p d rows d' h =>
    Emulator.contract.selectExclusions () p d.rt rows d'.rt (lift_run h).1
  selectEvaluations := fun _ p d rows d' h =>
    Emulator.contract.selectEvaluations () p d.rt rows d'.rt (lift_run h).1
  selectEvaluationComponents := fun _ p d rows d' h =>
    Emulator.contract.selectEvaluationComponents () p d.rt rows d'.rt (lift_run h).1
  selectVerdicts := fun _ p d rows d' h =>
    Emulator.contract.selectVerdicts () p d.rt rows d'.rt (lift_run h).1
  selectBudget := fun _ p d row d' h =>
    Emulator.contract.selectBudget () p d.rt row d'.rt (lift_run h).1
  lockBudget := fun _ p d row d' h =>
    Emulator.contract.lockBudget () p d.rt row d'.rt (lift_run h).1
  selectAccountCharges := fun _ p d rows d' h =>
    Emulator.contract.selectAccountCharges () p d.rt rows d'.rt (lift_run h).1
  selectEvaluationId := fun _ p d row d' h =>
    Emulator.contract.selectEvaluationId () p d.rt row d'.rt (lift_run h).1
  insertStudy := fun _ p d c d' h =>
    Emulator.contract.insertStudy () p d.rt c d'.rt (lift_run h).1
  insertCharge := fun _ p d c d' h =>
    Emulator.contract.insertCharge () p d.rt c d'.rt (lift_run h).1
  insertEnrollment := fun _ p d c d' h =>
    Emulator.contract.insertEnrollment () p d.rt c d'.rt (lift_run h).1
  insertScore := fun _ p d c d' h =>
    Emulator.contract.insertScore () p d.rt c d'.rt (lift_run h).1
  insertAdmission := fun _ p d c d' h =>
    Emulator.contract.insertAdmission () p d.rt c d'.rt (lift_run h).1
  insertExclusion := fun _ p d c d' h =>
    Emulator.contract.insertExclusion () p d.rt c d'.rt (lift_run h).1
  insertEvaluation := fun _ p d c d' h =>
    Emulator.contract.insertEvaluation () p d.rt c d'.rt (lift_run h).1
  insertEvaluationComponent := fun _ p d c d' h =>
    Emulator.contract.insertEvaluationComponent () p d.rt c d'.rt (lift_run h).1
  insertVerdict := fun _ p d c d' h =>
    Emulator.contract.insertVerdict () p d.rt c d'.rt (lift_run h).1
  markTerminal := fun _ p d c d' h =>
    Emulator.contract.markTerminal () p d.rt c d'.rt (lift_run h).1
  keyFixed := fun _ _ _ => rfl
  keyDrawn := fun _ _ _ => rfl
  rebuilt := fun d => Emulator.contract.rebuilt d.rt

/-- An insert into a relation read back in the order of its key. -/
private theorem insert_keeps {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {permits : Stored { d // valid d } α decode → Db codec → Option String}
    {add : Stored { d // valid d } α decode → Db codec → Db codec} {d d' : State codec}
    {c : Pgx.Typed.CommandResult}
    (h : (storage (codec := codec)).Runs (insert decode data permits add) d (.ok c) d')
    (hadd : ∀ s db, (add s db).rt = db.rt ∧ (add s db).drawn = db.drawn) :
    ((storage (codec := codec)).view d' = (storage (codec := codec)).view d ∧
        entropy d' = entropy d) ∧
      ∃ s, stored decode data = .ok s ∧ permits s d.toDb = none ∧ d'.toDb = add s d.toDb := by
  obtain ⟨h, hraw⟩ := h
  obtain ⟨s, hs, hperm, hdb⟩ := insert_run h
  exact ⟨keeps_of_db hdb hraw (hadd s d.toDb).1 (hadd s d.toDb).2, s, hs, hperm, hdb⟩

/-- The emulator meets the per-query contract of the protocol over the store. -/
theorem contract (codec : OutcomeCodec O) :
    ProtocolSqlContract (storage (codec := codec)) backend codec tables entropy where
  toSqlContract := runtimeContract
  pureKeeps := fun a d r d' h => by
    obtain ⟨-, rfl⟩ := same_of_run (x := (pure a : Emu codec _)) rfl h
    exact ⟨rfl, rfl⟩
  drawKeeps := fun d r d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (Except.ok (d.raw d.drawn), { d.toDb with drawn := d.drawn + 1 }) = (r, d'.toDb) := h
    obtain ⟨rfl, hdb⟩ := Prod.mk.inj h
    refine ⟨?_, fun t ht => ?_⟩
    · show d'.toDb.tables = d.toDb.tables
      rw [← hdb]
      rfl
    · cases ht
      refine ⟨rfl, ?_⟩
      show d'.toDb.drawn = d.drawn + 1
      rw [← hdb]
  rawFixed := fun _ _ _ _ h => h.2
  snapshotKeeps := fun body d r d' h => by
    obtain ⟨h, -⟩ := h
    have h : (match body () d.raw d.toDb with
      | (.ok a, d₁) => (Except.ok a, { d.toDb with drawn := d₁.drawn })
      | (.error e, d₁) => (.error e, { d.toDb with drawn := d₁.drawn })) = (r, d'.toDb) := h
    show d'.toDb.tables = d.toDb.tables
    cases hx : body () d.raw d.toDb with
    | mk r₁ d₁ =>
      rw [hx] at h
      cases r₁ <;> (rw [← (Prod.mk.inj h).2]; rfl)
  commitKeeps := fun body d r d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (match body () d.raw d.toDb with
      | (.ok a, d₁) => (Except.ok a, d₁)
      | (.error e, d₁) => (.error e, { d.toDb with drawn := d₁.drawn })) = (r, d'.toDb) := h
    cases hx : body () d.raw d.toDb with
    | mk r₁ d₁ =>
      rw [hx] at h
      cases r₁ with
      | ok a =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨(), a, ⟨hx, hraw⟩, fun b hb => (Except.ok.inj hb).symm⟩
      | error e =>
        obtain ⟨rfl, hdb⟩ := Prod.mk.inj h
        refine Or.inl ⟨?_, ?_, fun a ha => nomatch ha⟩
        · show d'.toDb.rt.view = d.rt.view
          rw [← hdb]
        · show d'.toDb.tables = d.toDb.tables
          rw [← hdb]
          rfl
  runtimeKeeps := fun _ _ x hq d a d' h => by
    cases hq <;> exact (lift_run h).2
  lockProtocol := fun _ p d row d' h => by
    obtain ⟨-, rfl⟩ := same_of_run (x := session.lockProtocol p) rfl h
    exact ⟨rfl, rfl, rfl⟩
  selectProtocolOffers := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolOffers p) rfl h
    cases hr
    exact ⟨rfl, rfl, rfl, fun xs hxs => select_ok _ hxs⟩
  selectProtocolReleases := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolReleases p) rfl h
    cases hr
    exact ⟨rfl, rfl, rfl, fun xs hxs => select_ok _ hxs⟩
  selectProtocolStudies := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolStudies p) rfl h
    cases hr
    refine ⟨rfl, rfl, rfl, fun xs hxs id => ?_⟩
    rw [select_ok _ hxs, List.find?_map, Option.map_map]
    rfl
  selectProtocolAllocations := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolAllocations p) rfl h
    cases hr
    refine ⟨rfl, rfl, rfl, fun xs hxs id => ?_⟩
    rw [select_ok _ hxs, List.filter_map, List.map_map]
    rfl
  selectProtocolCommitments := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolCommitments p) rfl h
    cases hr
    exact ⟨rfl, rfl, rfl, fun xs hxs => select_ok _ hxs⟩
  selectProtocolDeliveries := fun _ p d rows d' h => by
    obtain ⟨hr, rfl⟩ := same_of_run (x := session.selectProtocolDeliveries p) rfl h
    cases hr
    exact ⟨rfl, rfl, rfl, fun xs hxs => select_ok _ hxs⟩
  insertProtocolOffer := fun _ p d c d' h => by
    obtain ⟨⟨hv, he⟩, s, hs, -, hdb⟩ := insert_keeps h fun _ _ => ⟨rfl, rfl⟩
    refine ⟨hv, he, fun row x hrow hx hlast => ?_⟩
    obtain rfl := Emulator.stored_eq hs hrow hx
    show d'.toDb.tables = _
    rw [hdb]
    exact tables_ext (seq_last hlast) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl
  insertProtocolRelease := fun _ p d c d' h => by
    obtain ⟨⟨hv, he⟩, s, hs, -, hdb⟩ := insert_keeps h fun _ _ => ⟨rfl, rfl⟩
    refine ⟨hv, he, fun row x hrow hx hlast => ?_⟩
    obtain rfl := Emulator.stored_eq hs hrow hx
    show d'.toDb.tables = _
    rw [hdb]
    exact tables_ext rfl (seq_last hlast) (fun _ => rfl) (fun _ => rfl) rfl rfl
  insertProtocolStudy := fun _ p d c d' h => by
    obtain ⟨⟨hv, he⟩, s, hs, hperm, hdb⟩ := insert_keeps h fun _ _ => ⟨rfl, rfl⟩
    refine ⟨hv, he, fun row x hrow hx => ?_⟩
    obtain rfl := Emulator.stored_eq hs hrow hx
    have hchecks := firstFailing_none hperm
    have hnew : ∀ y ∈ d.studies, y.value.1 ≠ s.value.1 := fun y hy => by
      have := List.all_eq_true.mp (hchecks _ List.mem_cons_self) y hy
      simpa using this
    have hfree : ∀ y ∈ d.allocations, y.value.1 ≠ s.value.1 := fun y hy => by
      have := List.all_eq_true.mp
        (hchecks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) y hy
      simpa using this
    have hnone : (ordered byStudy d.studies).find? (fun y => decide (y.value.1 = s.value.1)) =
        none :=
      List.find?_eq_none.mpr fun y hy => by
        simpa using hnew y (Emulator.mem_ordered.mp hy)
    refine ⟨?_, ?_, ?_⟩
    · show ((ordered byStudy d.studies).find? fun y => decide (y.value.1 = s.value.1)).map _ = none
      rw [hnone]
      rfl
    · show ((ordered byOrdinal d.allocations).filter
        fun y => decide (y.value.1 = s.value.1)).map _ = []
      rw [List.filter_eq_nil_iff.mpr fun y hy => by
        simpa using hfree y (Emulator.mem_ordered.mp hy)]
      rfl
    · show d'.toDb.tables = _
      rw [hdb]
      refine tables_ext rfl rfl (fun i => ?_) (fun _ => rfl) rfl rfl
      show ((ordered byStudy (d.studies ++ [s])).find? fun y => decide (y.value.1 = i)).map _ =
        if i = s.value.1 then some s.value.2 else
          ((ordered byStudy d.studies).find? fun y => decide (y.value.1 = i)).map _
      rw [Emulator.ordered_append]
      by_cases hi : i = s.value.1
      · subst hi
        rw [find?_place_new (by simp) _ hnone, ite_eq_left rfl]
        rfl
      · rw [find?_place_neg (by simpa using Ne.symm hi), ite_eq_right hi]
  updateProtocolPaused := fun _ p d c d' h => by
    obtain ⟨h, hraw⟩ := h
    have h : (if (d.studies.any fun y => y.value.1 == ⟨p.studyId⟩) = true then
        ((Except.ok ⟨"UPDATE 1"⟩ : Except Store.Error Pgx.Typed.CommandResult),
          { d.toDb with studies := d.studies.map fun y =>
            if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y })
      else (.ok ⟨"UPDATE 0"⟩, d.toDb)) = (.ok c, d'.toDb) := h
    split at h
    · have hdb := (Prod.mk.inj h).2.symm
      obtain ⟨hv, he⟩ := keeps_of_db hdb hraw rfl rfl
      refine ⟨hv, he, fun _ x hx => ?_⟩
      show d'.toDb.tables = _
      rw [hdb]
      refine tables_ext rfl rfl (fun i => ?_) (fun _ => rfl) rfl rfl
      let f := fun (y : Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow) =>
        if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y
      have hid : ∀ y, (f y).value.1 = y.value.1 := fun y => by
        show (if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y).value.1 = _
        split <;> rfl
      have hf : ∀ a b, byStudy (f a) (f b) = byStudy a b := fun a b => by
        unfold byStudy
        rw [hid, hid]
      have hp : ((fun y : Stored SelectProtocolStudies.Row (StudyId × Nat × Bool) metaOfRow =>
          decide (y.value.1 = i)) ∘ f) = fun y => decide (y.value.1 = i) :=
        funext fun y => by
          show decide ((f y).value.1 = i) = _
          rw [hid]
      show ((ordered byStudy (d.studies.map f)).find? fun y => decide (y.value.1 = i)).map _ =
        if i = ⟨p.studyId⟩ then some (x.1, p.paused) else
          ((ordered byStudy d.studies).find? fun y => decide (y.value.1 = i)).map _
      have hx : ((ordered byStudy d.studies).find? fun y => decide (y.value.1 = ⟨p.studyId⟩)).map
          (·.value.2) = some x := hx
      rw [ordered_map hf, List.find?_map, hp]
      by_cases hi : i = ⟨p.studyId⟩
      · subst hi
        rw [ite_eq_left rfl]
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        have hyid : y.value.1 = ⟨p.studyId⟩ := by simpa using List.find?_some hy
        rw [hy]
        show some (f y).value.2 = _
        show some (if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y).value.2 = _
        rw [ite_eq_left hyid]
        rfl
      · rw [ite_eq_right hi]
        cases hy : (ordered byStudy d.studies).find? fun y => decide (y.value.1 = i) with
        | none => rfl
        | some y =>
          have hyid : y.value.1 = i := by simpa using List.find?_some hy
          show some (if y.value.1 = ⟨p.studyId⟩ then paused p.paused y else y).value.2 = _
          rw [ite_eq_right (hyid ▸ hi)]
          rfl
    · obtain ⟨hc, hdb⟩ := Prod.mk.inj h
      obtain rfl := state_eq hdb.symm hraw
      cases hc
      exact ⟨rfl, rfl, fun htag => absurd htag (by decide)⟩
  insertProtocolAllocation := fun _ p d c d' h => by
    have h : (storage (codec := codec)).Runs (fun raw db =>
      match natOf "protocol_allocations" "source_idx" p.sourceIdx with
      | .error e => (.error e, db)
      | .ok idx =>
        match db.offers.filter fun o => o.value.1 == idx with
        | [o] =>
          insert allocationOfRow
            ⟨p.studyId, p.ordinal, p.unitId, p.sourceIdx, p.allocationPrefix, p.deliveryCount,
              o.row.val.data⟩
            (fun s d => firstFailing
              [(d.allocations.all fun y =>
                  !(y.value.1 == s.value.1 && y.value.2.1 == s.value.2.1),
                  "protocol_allocations_pkey"),
                (d.allocations.all fun y =>
                    !(y.value.1 == s.value.1 &&
                      y.value.2.2.offer.unit == s.value.2.2.offer.unit),
                  "protocol_allocations_study_id_unit_id_key"),
                (d.studies.any fun y => y.value.1 == s.value.1,
                  "protocol_allocations_study_id_fkey")])
            (fun s d => { d with allocations := d.allocations ++ [s] }) raw db
        | _ => (.error (.writeRefused "protocol_allocations_source_idx_fkey"), db))
      d (.ok c) d' := h
    obtain ⟨h, hraw⟩ := h
    simp only at h
    split at h
    · cases (Prod.mk.inj h).1
    · rename_i idx hidx
      split at h
      · rename_i o ho
        obtain ⟨⟨hv, he⟩, s, hs, -, hdb⟩ :=
          insert_keeps (d := d) (d' := d') ⟨h, hraw⟩ fun _ _ => ⟨rfl, rfl⟩
        refine ⟨hv, he, fun row x hrow hx hoffer hlast => ?_⟩
        obtain ⟨hsrc, hdata, -⟩ := allocation_inv hx
        have hval := Emulator.stored_val hs
        have hsi : row.val.sourceIdx = p.sourceIdx := by rw [hrow]
        rw [hsi, hidx] at hsrc
        have hidx' : idx = x.2.2.sourceIdx := Except.ok.inj hsrc
        obtain ⟨o', ho', ho'v⟩ := List.mem_map.mp hoffer
        have hmem : o' ∈ d.offers.filter fun o => o.value.1 == idx :=
          List.mem_filter.mpr ⟨Emulator.mem_ordered.mp ho', by rw [ho'v, hidx']; simp⟩
        rw [ho] at hmem
        obtain rfl := List.mem_singleton.mp hmem
        have hodata := offer_inv o'.decodes
        rw [ho'v] at hodata
        have hsame : allocationOfRow row = allocationOfRow s.row :=
          allocationOfRow_congr (by rw [hrow, hval]) (by rw [hrow, hval]) (by rw [hrow, hval])
            (by rw [hrow, hval]) (by rw [hrow, hval]) (by rw [hrow, hval])
            (by rw [hdata, hval]; exact hodata.symm)
        rw [hsame, s.decodes] at hx
        obtain rfl := Except.ok.inj hx
        show d'.toDb.tables = _
        rw [hdb]
        refine tables_ext rfl rfl (fun _ => rfl) (fun i => ?_) rfl rfl
        show ((ordered byOrdinal (d.allocations ++ [s])).filter
            fun y => decide (y.value.1 = i)).map (·.value.2) =
          if i = s.value.1 then
            ((ordered byOrdinal d.allocations).filter fun y => decide (y.value.1 = i)).map
              (·.value.2) ++ [s.value.2]
          else ((ordered byOrdinal d.allocations).filter fun y => decide (y.value.1 = i)).map
            (·.value.2)
        rw [Emulator.ordered_append]
        by_cases hi : i = s.value.1
        · subst hi
          rw [ite_eq_left rfl,
            filter_place_last byOrdinal_asymm byOrdinal_trans (by simp) _
              (sorted_ordered byOrdinal_asymm byOrdinal_trans _) fun z hz hpz => ?_,
            List.map_append]
          · rfl
          · have hzid : z.value.1 = s.value.1 := by simpa using hpz
            have hlt := hlast z.value.2 (List.mem_map_of_mem (List.mem_filter.mpr ⟨hz, hpz⟩))
            simp [byOrdinal, hzid, hlt]
        · rw [ite_eq_right hi, filter_place_neg (by simpa using Ne.symm hi)]
      · cases (Prod.mk.inj h).1
  insertProtocolCommitment := fun _ p d c d' h => by
    have h : (storage (codec := codec)).Runs (fun raw db =>
      match joinedOf db p with
      | .error e => (.error e, db)
      | .ok j =>
        insert commitmentOfRow
          ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal, j.unitId,
            j.sourceIdx, j.allocationPrefix, j.deliveryCount, j.data⟩
          (fun s d => firstFailing
            [(d.commitments.all fun y => y.value.1 != s.value.1, "protocol_commitments_pkey"),
              (d.studies.any fun y => y.value.1 == s.value.2.1,
                "protocol_commitments_study_id_fkey")])
          (fun s d => { d with commitments := d.commitments ++ [s] }) raw db)
      d (.ok c) d' := h
    obtain ⟨h, hraw⟩ := h
    simp only at h
    split at h
    · cases (Prod.mk.inj h).1
    · rename_i j hj
      obtain ⟨⟨hv, he⟩, s, hs, -, hdb⟩ :=
        insert_keeps (d := d) (d' := d') ⟨h, hraw⟩ fun _ _ => ⟨rfl, rfl⟩
      refine ⟨hv, he, fun row x hq hi hk hss hao hx halloc hlast => ?_⟩
      have hval := Emulator.stored_val hs
      have hsq : s.row.val.seq = some p.seq := by rw [hval]
      have hsi : s.row.val.studyId = some p.studyId := by rw [hval]
      have hsk : s.row.val.kind = some p.kind := by rw [hval]
      have hsss : s.row.val.sourceStart = p.sourceStart := by rw [hval]
      have hxs : x = s.value := by
        rcases joinedOf_ok hj with ⟨hkind, ⟨ss, hstart⟩, -, -⟩ |
          ⟨hkind, -, ordinal, k, a, hord, hk', ha, rfl⟩
        · rw [hkind] at hk hsk
          rw [hstart] at hss hsss
          rw [commitment_registration hq hi hk hss,
            ← commitment_registration hsq hsi hsk hsss, s.decodes] at hx
          exact (Except.ok.inj hx).symm
        · rw [hkind] at hk hsk
          obtain ⟨u, si, ap, dc, data, r, -, -, -, -, -, hr, hn, hx2⟩ :=
            commitment_allocation hq hi hk hx
          obtain ⟨u', si', ap', dc', data', r', hu', hsi', hap', hdc', hdata', hr', hn', hs2⟩ :=
            commitment_allocation hsq hsi hsk s.decodes
          have hu : some a.row.val.unitId = some u' := by rw [← hu', hval]
          have hsi'' : some a.row.val.sourceIdx = some si' := by rw [← hsi', hval]
          have hap'' : some a.row.val.allocationPrefix = some ap' := by rw [← hap', hval]
          have hdc'' : some a.row.val.deliveryCount = some dc' := by rw [← hdc', hval]
          have hdata'' : some a.row.val.data = some data' := by rw [← hdata', hval]
          cases hu
          cases hsi''
          cases hap''
          cases hdc''
          cases hdata''
          have hx22 : x.2.2 = .allocation r := by rw [hx2]
          have hx21 : x.2.1 = ⟨p.studyId⟩ := by rw [hx2]
          obtain ⟨i, k', hi', hk'', hmem⟩ := halloc r hx22
          rw [hord] at hi'
          cases hi'
          rw [hk'] at hk''
          cases hk''
          obtain ⟨a', ha', ha'v⟩ := List.mem_map.mp hmem
          obtain ⟨ha'mem, ha'id⟩ := List.mem_filter.mp ha'
          have ha'id : a'.value.1 = ⟨p.studyId⟩ :=
            (of_decide_eq_true ha'id : a'.value.1 = x.2.1).trans hx21
          have hin : a' ∈ d.allocations.filter fun a =>
              a.value.1 == ⟨p.studyId⟩ && a.value.2.1 == k :=
            List.mem_filter.mpr ⟨Emulator.mem_ordered.mp ha'mem, by simp [ha'id, ha'v]⟩
          rw [ha] at hin
          obtain rfl := List.mem_singleton.mp hin
          obtain ⟨-, -, hrec⟩ := allocation_inv a'.decodes
          rw [ha'v] at hrec
          rw [recordOf_table hrec] at hr'
          cases Except.ok.inj hr'
          rw [hn] at hn'
          exact Prod.ext (Except.ok.inj hn') (hx2.trans hs2.symm)
      subst hxs
      show d'.toDb.tables = _
      rw [hdb]
      exact tables_ext rfl rfl (fun _ => rfl) (fun _ => rfl) (seq_last hlast) rfl
  insertProtocolDelivery := fun _ p d c d' h => by
    obtain ⟨⟨hv, he⟩, s, hs, -, hdb⟩ := insert_keeps h fun _ _ => ⟨rfl, rfl⟩
    refine ⟨hv, he, fun row x hrow hx hlast => ?_⟩
    obtain rfl := Emulator.stored_eq hs hrow hx
    show d'.toDb.tables = _
    rw [hdb]
    exact tables_ext rfl rfl (fun _ => rfl) (fun _ => rfl) rfl (seq_last hlast)

/-! ## Forward steps

The result of a program on a database, computed: the result of a bind from the result of its
first program, the rows a select returns, the row an insert stores. A move of `runMoveWith`
that the protocol plans as a journal update, an operation of the runtime or a drain then runs
to the reply and the database its parts run to. -/

section Forward

variable {α β : Type}

/-- The rest of a program after the result of its first part: a failure ends it. -/
def next (r : Except Store.Error α × Db codec)
    (k : α → Db codec → Except Store.Error β × Db codec) : Except Store.Error β × Db codec :=
  match r with
  | (.ok a, d) => k a d
  | (.error e, d) => (.error e, d)

theorem next_ok (a : α) (d : Db codec) (k : α → Db codec → Except Store.Error β × Db codec) :
    next (.ok a, d) k = k a d := rfl

theorem next_error (e : Store.Error) (d : Db codec)
    (k : α → Db codec → Except Store.Error β × Db codec) :
    next (.error e, d) k = (.error e, d) := rfl

theorem bind_apply (x : Emu codec α) (f : α → Emu codec β) (raw : Nat → Ticket) (d : Db codec) :
    (x >>= f) raw d = next (x raw d) fun a d' => f a raw d' := rfl

theorem pure_apply (a : α) (raw : Nat → Ticket) (d : Db codec) :
    (pure a : Emu codec α) raw d = (.ok a, d) := rfl

theorem throw_apply (e : Store.Error) (raw : Nat → Ticket) (d : Db codec) :
    (throw e : Emu codec α) raw d = (.error e, d) := rfl

theorem ofExcept_apply (r : Except Store.Error α) (raw : Nat → Ticket) (d : Db codec) :
    (MonadExcept.ofExcept r : Emu codec α) raw d = (r, d) := by
  cases r <;> rfl

theorem forM_nil_apply (f : α → Emu codec Unit) (raw : Nat → Ticket) (d : Db codec) :
    ([] : List α).forM f raw d = (.ok (), d) := rfl

theorem forM_cons_apply (a : α) (as : List α) (f : α → Emu codec Unit) (raw : Nat → Ticket)
    (d : Db codec) : (a :: as).forM f raw d = next (f a raw d) fun _ d' => as.forM f raw d' := rfl

/-- A draw returns the ticket of the tape at the number drawn. -/
theorem draw_apply (raw : Nat → Ticket) (d : Db codec) :
    (TicketSource.draw : Emu codec Ticket) raw d =
      (.ok (raw d.drawn), { d with drawn := d.drawn + 1 }) := rfl

/-- A writing transaction whose body returns keeps what the body wrote. -/
theorem transact_ok {body : Unit → Emu codec α} {raw : Nat → Ticket} {d d' : Db codec} {a : α}
    (h : body () raw d = (.ok a, d')) :
    (backend (codec := codec)).transact false body raw d = (.ok a, d') := by
  show (match body () raw d with
    | (Except.ok a, d') =>
      if false then (Except.ok a, { d with drawn := d'.drawn }) else (Except.ok a, d')
    | (Except.error e, d') => (Except.error e, { d with drawn := d'.drawn })) = _
  rw [h]
  rfl

/-- A read-only transaction keeps the tables and the tickets its body drew. -/
theorem transact_snapshot (body : Unit → Emu codec α) (raw : Nat → Ticket) (d : Db codec) :
    (backend (codec := codec)).transact true body raw d =
      ((body () raw d).1, { d with drawn := (body () raw d).2.drawn }) := by
  show (match body () raw d with
    | (Except.ok a, d') =>
      if true then (Except.ok a, { d with drawn := d'.drawn }) else (Except.ok a, d')
    | (Except.error e, d') => (Except.error e, { d with drawn := d'.drawn })) = _
  cases h : body () raw d with
  | mk r d' => cases r <;> rfl

/-- A row that decodes to a given value. -/
abbrev Holding {ρ : Type} (decode : ρ → Except Store.Error α) (x : α) : Type :=
  { r : ρ // decode r = .ok x }

/-- The row, stored with the value. -/
abbrev Holding.stored {ρ : Type} {decode : ρ → Except Store.Error α} {x : α}
    (r : Holding decode x) : Stored ρ α decode :=
  ⟨r.val, x, r.property⟩

/-- Columns that pass the checks of their relation and decode are stored as their row. -/
theorem stored_holding {δ : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ} {x : α}
    (r : { d // valid d }) (hr : r.val = data) (hx : decode r = .ok x) :
    stored decode data = .ok (Holding.stored ⟨r, hx⟩) := by
  subst hr
  unfold stored
  rw [dite_eq_left r.property]
  split
  · rename_i y hd
    have hy : y = x := Except.ok.inj (hd.symm.trans hx)
    subst hy
    rfl
  · rename_i e hd
    rw [hx] at hd
    cases hd

/-- An insert of columns that decode, permitted by the keys of the relation, adds their row. -/
theorem insert_apply {δ : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {permits : Stored { d // valid d } α decode → Db codec → Option String}
    {add : Stored { d // valid d } α decode → Db codec → Db codec} (raw : Nat → Ticket)
    (d : Db codec) {x : α} (r : { d // valid d }) (hr : r.val = data) (hx : decode r = .ok x)
    (hp : permits (Holding.stored ⟨r, hx⟩) d = none) :
    insert decode data permits add raw d =
      (.ok ⟨"INSERT 0 1"⟩, add (Holding.stored ⟨r, hx⟩) d) := by
  unfold insert
  rw [stored_holding r hr hx]
  simp only [hp]

/-- An insert of the runtime of columns that decode adds their row. -/
theorem runtimeInsert_apply {δ : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {add : Stored { d // valid d } α decode → Emulator.Tables → Emulator.Tables}
    (raw : Nat → Ticket) (d : Db codec) {x : α} (r : { d // valid d }) (hr : r.val = data)
    (hx : decode r = .ok x) :
    lift (Emulator.insert decode data add) raw d =
      (.ok ⟨"INSERT 0 1"⟩, { d with rt := add (Holding.stored ⟨r, hx⟩) d.rt }) := by
  unfold lift Emulator.insert
  rw [stored_holding r hr hx]

/-! The journal. -/

theorem lockWith_apply (raw : Nat → Ticket) (d : Db codec) :
    lockWith (session (codec := codec)) raw d = (.ok (), d) := by
  have hv : LockProtocol.ValidPred ⟨1⟩ :=
    (LockProtocol.specializedPred_iff_validPred _).mp trivial
  have hlock : (session (codec := codec)).lockProtocol {} raw d = (.ok (some ⟨⟨1⟩, hv⟩), d) := by
    show (Except.ok (if h : LockProtocol.ValidPred ⟨1⟩ then
      some (⟨⟨1⟩, h⟩ : LockProtocol.Row) else none), d) = _
    rw [dite_eq_left hv]
  simp only [lockWith, bind_apply, hlock, next_ok, Option.isSome_some, ↓reduceIte, pure_apply]

/-- A load of the journal returns the tables of the database when its offers are stored under
their positions. -/
theorem loadTablesWith_apply (raw : Nat → Ticket) (d : Db codec) (h : d.tables.indexed = true) :
    loadTablesWith session codec raw d = (.ok d.tables, d) := by
  have hrows : loadRowsWith session codec raw d =
      (.ok ⟨(ordered bySeq d.offers).map (·.value), (ordered bySeq d.releases).map (·.value),
        (ordered byStudy d.studies).map (·.value), (ordered byOrdinal d.allocations).map (·.value),
        (ordered bySeq d.commitments).map (·.value),
        (ordered bySeq d.deliveries).map (·.value)⟩, d) := by
    have sel₁ : (session (codec := codec)).selectProtocolOffers {} raw d =
        (.ok ((ordered bySeq d.offers).map (·.row)).toArray, d) := rfl
    have sel₂ : (session (codec := codec)).selectProtocolReleases {} raw d =
        (.ok ((ordered bySeq d.releases).map (·.row)).toArray, d) := rfl
    have sel₃ : (session (codec := codec)).selectProtocolStudies {} raw d =
        (.ok ((ordered byStudy d.studies).map (·.row)).toArray, d) := rfl
    have sel₄ : (session (codec := codec)).selectProtocolAllocations {} raw d =
        (.ok ((ordered byOrdinal d.allocations).map (·.row)).toArray, d) := rfl
    have sel₅ : (session (codec := codec)).selectProtocolCommitments {} raw d =
        (.ok ((ordered bySeq d.commitments).map (·.row)).toArray, d) := rfl
    have sel₆ : (session (codec := codec)).selectProtocolDeliveries {} raw d =
        (.ok ((ordered bySeq d.deliveries).map (·.row)).toArray, d) := rfl
    simp only [loadRowsWith, bind_apply, sel₁, sel₂, sel₃, sel₄, sel₅, sel₆, next_ok,
      Emulator.mapM_rows, ofExcept_apply, pure_apply]
  have htables : (⟨(ordered bySeq d.offers).map (·.value), (ordered bySeq d.releases).map (·.value),
      (ordered byStudy d.studies).map (·.value), (ordered byOrdinal d.allocations).map (·.value),
      (ordered bySeq d.commitments).map (·.value),
      (ordered bySeq d.deliveries).map (·.value)⟩ : Rows O).tables = d.tables := by
    refine tables_ext rfl rfl (fun id => ?_) (fun id => ?_) rfl rfl
    · show (((ordered byStudy d.studies).map (·.value)).find? fun x => decide (x.1 = id)).map (·.2) =
        ((ordered byStudy d.studies).find? fun x => decide (x.value.1 = id)).map (·.value.2)
      rw [List.find?_map, Option.map_map]
      rfl
    · show (((ordered byOrdinal d.allocations).map (·.value)).filter fun x =>
          decide (x.1 = id)).map (·.2) =
        ((ordered byOrdinal d.allocations).filter fun x => decide (x.value.1 = id)).map (·.value.2)
      rw [List.filter_map, List.map_map]
      rfl
  simp only [loadTablesWith, bind_apply, hrows, next_ok, htables, h, ↓reduceIte, pure_apply]

/-! The store. -/

private theorem ok_bind {γ : Type} (a : α) (f : α → Except Store.Error γ) :
    (Except.ok a >>= f) = f a := rfl

private theorem mapM_rows₂ {κ ρ : Type} {decode : ρ → Except Store.Error α}
    (l : List (κ × Stored ρ α decode)) :
    (l.map fun x => x.2.row).mapM decode = .ok (l.map fun x => x.2.value) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.mapM_cons, x.2.decodes, ih]
    rfl

/-- The rows of a study `select_evaluations.sql` returns. -/
def evaluationRows (d : Db codec) (i : String) : List SelectEvaluations.Row :=
  (ordered Emulator.byPrefix (d.rt.evaluations.filter fun x => x.1 == i)).map (·.2.row)

/-- The rows of a study `select_evaluation_components.sql` returns. -/
def componentRows (d : Db codec) (i : String) : List SelectEvaluationComponents.Row :=
  (ordered Emulator.byComponent (d.rt.components.filter fun c => d.rt.evaluations.any fun x =>
    x.1 == i && x.2.row.val.id == c.row.val.evaluationId)).map (·.row)

/-- The rows of a study `select_verdicts.sql` returns. -/
def verdictRows (d : Db codec) (i : String) : List SelectVerdicts.Row :=
  (ordered Emulator.byCondition (d.rt.verdicts.filter fun v => d.rt.evaluations.any fun x =>
    x.1 == i && x.2.row.val.id == v.row.val.evaluationId)).map (·.row)

/-- The store a load of a study reads: its row with its enrollments, scores, admissions and
exclusions as their selects return them, and the given evaluations. -/
def loaded (d : Db codec) (i : String) (study : Study) (evaluations : List Evaluation) : Store :=
  { Store.initial [] with
    studies := [study]
    enrollmentRows := (ordered Emulator.byOrdinal (d.rt.enrollments.filter fun x => x.1 == i)).map
      fun x => (study.id, x.2.value)
    scoreRows := (d.rt.scores.filter fun x => x.1 == i).map fun x => (study.id, x.2.value)
    admissionRows := (ordered Emulator.byPosition (d.rt.admissions.filter fun x => x.1 == i)).map
      fun x => (study.id, x.2.value)
    exclusionRows := (d.rt.exclusions.filter fun x => x.1 == i).map
      fun x => (study.id, exclusionOfRow x.2)
    evaluationRows := evaluations.map (study.id, ·) }

/-- A load of a stored study, under its row lock or on a snapshot, returns its identity and
its rows, the evaluations those its rows decode to. -/
theorem loadLockedWith_apply {d : Db codec} {i : String}
    {s : Stored SelectStudy.Row Study studyOfRow} {failing : List String}
    {evaluations : List Evaluation} (readOnly : Bool) (raw : Nat → Ticket)
    (hs : (d.rt.studies.find? fun s => s.row.val.id == i) = some s)
    (hfail : terminalFailingOf s.value.terminalEvaluation (verdictRows d i) = .ok failing)
    (hev : (evaluationRows d i).mapM (fun r => evaluationOfRows s.value.terminalEvaluation failing
      r (componentRows d i) (verdictRows d i)) = .ok evaluations) :
    loadLockedWith runtime ⟨i⟩ readOnly raw d =
      (.ok (s.value.id, loaded d i s.value evaluations), d) := by
  have lock : (runtime (codec := codec)).lockStudy { id := i } raw d =
      (.ok (some ⟨⟨i⟩, (LockStudy.specializedPred_iff_validPred _).mp trivial⟩), d) := by
    show (Except.ok ((d.rt.studies.find? fun s => s.row.val.id == i).map fun _ =>
      (⟨⟨i⟩, (LockStudy.specializedPred_iff_validPred _).mp trivial⟩ : LockStudy.Row)),
      ({ d with rt := d.rt } : Db codec)) = _
    rw [hs]
    rfl
  have sel₀ : (runtime (codec := codec)).selectStudy { id := i } raw d = (.ok (some s.row), d) := by
    show (Except.ok ((d.rt.studies.find? fun s => s.row.val.id == i).map (·.row)),
      ({ d with rt := d.rt } : Db codec)) = _
    rw [hs]
    rfl
  have sel₁ : (runtime (codec := codec)).selectEnrollments { studyId := i } raw d =
      (.ok ((ordered Emulator.byOrdinal (d.rt.enrollments.filter fun x => x.1 == i)).map
        (·.2.row)).toArray, d) := rfl
  have sel₂ : (runtime (codec := codec)).selectScores { studyId := i } raw d =
      (.ok ((d.rt.scores.filter fun x => x.1 == i).map (·.2.row)).toArray, d) := rfl
  have sel₃ : (runtime (codec := codec)).selectAdmissions { studyId := i } raw d =
      (.ok ((ordered Emulator.byPosition (d.rt.admissions.filter fun x => x.1 == i)).map
        (·.2.row)).toArray, d) := rfl
  have sel₄ : (runtime (codec := codec)).selectExclusions { studyId := i } raw d =
      (.ok ((d.rt.exclusions.filter fun x => x.1 == i).map (·.2)).toArray, d) := rfl
  have sel₅ : (runtime (codec := codec)).selectEvaluations { studyId := i } raw d =
      (.ok (evaluationRows d i).toArray, d) := rfl
  have sel₆ : (runtime (codec := codec)).selectEvaluationComponents { studyId := i } raw d =
      (.ok (componentRows d i).toArray, d) := rfl
  have sel₇ : (runtime (codec := codec)).selectVerdicts { studyId := i } raw d =
      (.ok (verdictRows d i).toArray, d) := rfl
  have hstore : storeOfRows s.value
      ((ordered Emulator.byOrdinal (d.rt.enrollments.filter fun x => x.1 == i)).map
        (·.2.row)).toArray
      ((d.rt.scores.filter fun x => x.1 == i).map (·.2.row)).toArray
      ((ordered Emulator.byPosition (d.rt.admissions.filter fun x => x.1 == i)).map
        (·.2.row)).toArray
      ((d.rt.exclusions.filter fun x => x.1 == i).map (·.2)).toArray
      (evaluationRows d i).toArray (componentRows d i).toArray (verdictRows d i).toArray =
        .ok (loaded d i s.value evaluations) := by
    rw [storeOfRows_eq]
    simp only [mapM_rows₂, hfail, hev, ok_bind, loaded, List.map_map]
    rfl
  cases readOnly <;>
    simp only [loadLockedWith, lockStudyWith, loadWith, loadStudyWith, bind_apply, lock, sel₀,
      sel₁, sel₂, sel₃, sel₄, sel₅, sel₆, sel₇, next_ok, Option.isSome_some, ↓reduceIte,
      pure_apply, s.decodes, ofExcept_apply, hstore, Except.map, loaded, List.head?_cons,
      Bool.false_eq_true]

/-- A load of a stored study without an evaluation returns its identity and its rows. -/
theorem loadLockedWith_fresh {d : Db codec} {i : String}
    {s : Stored SelectStudy.Row Study studyOfRow} (readOnly : Bool) (raw : Nat → Ticket)
    (hs : (d.rt.studies.find? fun s => s.row.val.id == i) = some s)
    (hterm : s.value.terminalEvaluation = none)
    (hnone : (d.rt.evaluations.filter fun x => x.1 == i) = []) :
    loadLockedWith runtime ⟨i⟩ readOnly raw d = (.ok (s.value.id, loaded d i s.value []), d) := by
  refine loadLockedWith_apply (failing := []) readOnly raw hs ?_ ?_
  · rw [hterm]
    rfl
  · unfold evaluationRows
    rw [hnone]
    rfl

/-- A load of a stored study with one evaluation, stored without verdicts under a decision
that names no failing condition, returns its identity and its rows with the evaluation. -/
theorem loadLockedWith_evaluated {d : Db codec} {i : String}
    {s : Stored SelectStudy.Row Study studyOfRow} {e : Evaluation}
    {h : Holding Emulator.headerOfRow e.header}
    {cs : List (Stored SelectEvaluationComponents.Row (Nat × Rat) Emulator.componentOfRow)}
    (readOnly : Bool) (raw : Nat → Ticket)
    (hs : (d.rt.studies.find? fun s => s.row.val.id == i) = some s)
    (hevaluations : d.rt.evaluations = [(i, h.stored)]) (hcomponents : d.rt.components = cs)
    (hverdicts : d.rt.verdicts = []) (hid : h.val.val.id = e.id.value)
    (hcs : componentsOf e.id.value (cs.map (·.row)) = .ok e.components)
    (hall : ∀ c ∈ cs, c.row.val.evaluationId = e.id.value)
    (hsorted : ordered Emulator.byComponent cs = cs) (hnone : e.verdicts = [])
    (hdecision : Decision.ofLabel e.decision.toLabel [] = e.decision) :
    loadLockedWith runtime ⟨i⟩ readOnly raw d =
      (.ok (s.value.id, loaded d i s.value [e]), d) := by
  have hvr : verdictRows d i = [] := by
    unfold verdictRows
    rw [hverdicts]
    rfl
  have her : evaluationRows d i = [h.val] := by
    unfold evaluationRows
    rw [hevaluations]
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil]
    rfl
  have hcr : componentRows d i = cs.map (·.row) := by
    unfold componentRows
    rw [hcomponents, hevaluations]
    have hkeep : (cs.filter fun c => [(i, h.stored)].any fun x =>
        x.1 == i && x.2.row.val.id == c.row.val.evaluationId) = cs := by
      refine List.filter_eq_self.mpr fun c hc => ?_
      simp only [List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_and, Bool.or_false]
      show (h.val.val.id == c.row.val.evaluationId) = true
      rw [hid, hall c hc]
      exact beq_self_eq_true _
    rw [hkeep, hsorted]
  have hheader : evaluationOfRows none [] h.val [] [] = .ok e.header := h.property
  have hlabel : h.val.val.decision = e.decision.toLabel := by
    rw [← (evaluationOfRows_header hheader).2.1]
    exact Decision.toLabel_ofLabel _ _
  have heq : ({ e.header with
      components := e.components
      verdicts := []
      decision := Decision.ofLabel e.decision.toLabel [] } : Evaluation) = e := by
    obtain ⟨_, _, _, _, _, vs, dec, _⟩ := e
    cases hnone
    simp only at hdecision
    simp only [Evaluation.header, hdecision]
  refine loadLockedWith_apply (failing := []) readOnly raw hs ?_ ?_
  · rw [hvr]
    cases s.value.terminalEvaluation <;> rfl
  · rw [her, hvr, hcr]
    simp only [List.mapM_cons, List.mapM_nil]
    rw [evaluationOfRows_eq, hheader, hid, hcs, hlabel]
    refine Eq.trans ?_ (congrArg (fun x => Except.ok [x]) heq)
    cases s.value.terminalEvaluation with
    | none => rfl
    | some t =>
      dsimp only
      split <;> rfl

/-- A load of the study a move names returns its rows when the stored identity is the one
named. -/
theorem loadCanonicalWith_apply {d : Db codec} {id : StudyId} {st : Store} {readOnly : Bool}
    {raw : Nat → Ticket}
    (h : loadLockedWith (runtime (codec := codec)) id readOnly raw d = (.ok (id, st), d)) :
    loadCanonicalWith runtime id readOnly raw d = (.ok st, d) := by
  simp only [loadCanonicalWith, bind_apply, h, next_ok, ↓reduceIte, pure_apply]

/-- An operation on a study returns the result of its transition on the rows the load
returns, and writes the rows the transition appended. -/
theorem studyOpIn_apply {host : Host O} {id : StudyId}
    {f : Host O → StudyId → Store → Except Savi.Error (α × Store)} {raw : Nat → Ticket}
    {d d' : Db codec} {i : StudyId} {st st' : Store} {a : α}
    (hload : loadLockedWith (runtime (codec := codec)) id false raw d = (.ok (i, st), d))
    (hf : f host i st = .ok (a, st'))
    (hwrite : writeWith (runtime (codec := codec)) (appended st st') raw d = (.ok (), d')) :
    studyOpIn runtime host id f raw d = (.ok a, d') := by
  simp only [studyOpIn, bind_apply, hload, next_ok, hf, Except.mapError, ofExcept_apply, hwrite,
    pure_apply]

/-! Writes of the store. -/

/-- A rational whose numerator and denominator are within the limit of the `numeric` columns. -/
def Fits (q : Rat) : Prop :=
  (Codec.ratToPair q).1.digits.size ≤ Codec.maxNumericGroups ∧
    (Codec.ratToPair q).2.digits.size ≤ Codec.maxNumericGroups

instance (q : Rat) : Decidable (Fits q) := inferInstanceAs (Decidable (_ ∧ _))

theorem checkNumericPair_fits (table field : String) {q : Rat} (h : Fits q) :
    checkNumericPair table field (Codec.ratToPair q).1 (Codec.ratToPair q).2 = .ok () := by
  unfold checkNumericPair
  simp only [gt_iff_lt, Nat.not_lt.mpr h.1, Nat.not_lt.mpr h.2, ↓reduceIte]
  rfl

theorem int64Of_lt (table column : String) {n : Nat} (h : n < 2 ^ 63) :
    int64Of table column n = .ok (Int64.ofNat n) := by
  unfold int64Of Codec.int64OfNat?
  rw [ite_eq_left h]

/-- An enrollment within the limits of its columns is written as its row. -/
theorem writeEnrollmentWith_apply (id : StudyId) {e : Enrollment} (raw : Nat → Ticket)
    (d : Db codec) (ho : e.ordinal < 2 ^ 63) (hq : ∀ q, e.propensity = some q → Fits q) :
    ∃ r : Holding enrollmentOfRow e,
      writeEnrollmentWith runtime id e raw d =
        (.ok (), { d with
          rt := { d.rt with enrollments := d.rt.enrollments ++ [(id.value, r.stored)] } }) := by
  obtain ⟨p, hp, hid⟩ : ∃ p, enrollmentParams id e = .ok p ∧ p.studyId = id.value := by
    unfold enrollmentParams
    rw [int64Of_lt _ _ ho]
    cases hprop : e.propensity with
    | none => exact ⟨_, rfl, rfl⟩
    | some q =>
      simp only [ok_bind, Option.map_some, checkNumericPair_fits _ _ (hq q hprop)]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨r, hr, hx⟩ := enrollmentOfRow_enrollmentParams hp
  refine ⟨⟨r, hx⟩, ?_⟩
  have hinsert : (runtime (codec := codec)).insertEnrollment p raw d = _ :=
    runtimeInsert_apply
      (add := fun s t => { t with enrollments := t.enrollments ++ [(p.studyId, s)] }) raw d r hr hx
  simp only [writeEnrollmentWith, bind_apply, ofExcept_apply, hp, next_ok, hinsert, pure_apply, hid]

/-- A score within the limit of its columns is written as its row. -/
theorem writeScoreWith_apply (id : StudyId) {x : Score} (raw : Nat → Ticket) (d : Db codec)
    (hq : Fits x.value) :
    ∃ r : Holding scoreOfRow x,
      writeScoreWith runtime id x raw d =
        (.ok (), { d with rt := { d.rt with scores := d.rt.scores ++ [(id.value, r.stored)] } }) := by
  refine ⟨⟨_, scoreOfRow_scoreParams id x⟩, ?_⟩
  have hinsert : (runtime (codec := codec)).insertScore (scoreParams id x) raw d = _ :=
    runtimeInsert_apply
      (add := fun s t => { t with scores := t.scores ++ [((scoreParams id x).studyId, s)] }) raw d
      _ rfl (scoreOfRow_scoreParams id x)
  have hcheck : checkNumericPair "scores" "value" (scoreParams id x).valueNumerator
      (scoreParams id x).valueDenominator = .ok () := checkNumericPair_fits "scores" "value" hq
  simp only [writeScoreWith, bind_apply, ofExcept_apply, hcheck, next_ok, hinsert, pure_apply]
  rfl

/-- An admission within the limit of its column is written as its row. -/
theorem writeAdmissionWith_apply (id : StudyId) {x : Admission} (raw : Nat → Ticket)
    (d : Db codec) (hp : x.position < 2 ^ 63) :
    ∃ r : Holding admissionOfRow x,
      writeAdmissionWith runtime id x raw d =
        (.ok (), { d with
          rt := { d.rt with admissions := d.rt.admissions ++ [(id.value, r.stored)] } }) := by
  have hparams : admissionParams id x =
      .ok { studyId := id.value, position := Int64.ofNat x.position, unitId := x.unit.value } := by
    unfold admissionParams
    rw [int64Of_lt _ _ hp]
    rfl
  obtain ⟨r, hr, hx⟩ := admissionOfRow_admissionParams hparams
  refine ⟨⟨r, hx⟩, ?_⟩
  have hinsert : (runtime (codec := codec)).insertAdmission
      { studyId := id.value, position := Int64.ofNat x.position, unitId := x.unit.value } raw d =
        _ :=
    runtimeInsert_apply
      (add := fun s t => { t with admissions := t.admissions ++ [(id.value, s)] }) raw d r hr hx
  simp only [writeAdmissionWith, bind_apply, ofExcept_apply, hparams, next_ok, hinsert, pure_apply]

/-- The components of an evaluation are written as the rows of their parameters. -/
private theorem writeComponents_apply (e : Evaluation) (raw : Nat → Ticket) :
    ∀ (xs : List (Nat × Rat)) (ps : List InsertEvaluationComponent.Params)
      (rows : List SelectEvaluationComponents.Row) (d : Db codec),
      xs.mapM (fun x => componentParams e x.1 x.2) = .ok ps →
      rows.map Subtype.val = ps.map componentData →
      ∃ cs : List (Stored SelectEvaluationComponents.Row (Nat × Rat) Emulator.componentOfRow),
        cs.map (·.row) = rows ∧ cs.map (·.value) = xs ∧
        (∀ c ∈ cs, c.row.val.evaluationId = e.id.value) ∧
        (xs.forM fun x => writeComponentWith runtime e x.1 x.2) raw d =
          (.ok (), { d with rt := { d.rt with components := d.rt.components ++ cs } })
  | [], ps, rows, d, hps, hrows => by
    cases hps
    obtain rfl : rows = [] := List.map_eq_nil_iff.mp hrows
    refine ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp only [forM_nil_apply, List.append_nil]
  | x :: xs, ps, rows, d, hps, hrows => by
    rw [List.mapM_cons] at hps
    obtain ⟨p, hp, hps⟩ := bind_ok.mp hps
    obtain ⟨ps', hps', hps⟩ := bind_ok.mp hps
    cases hps
    obtain ⟨r, rows', rfl, hr, hrows'⟩ := List.map_eq_cons_iff.mp hrows
    have hr : r.val = componentData p := hr
    have hx : Emulator.componentOfRow r = .ok (x.1, x.2) := by
      show (natOf32 "evaluation_components" "component" r.val.component >>= fun index =>
        ratOf "evaluation_components" "wealth" r.val.wealthNumerator r.val.wealthDenominator >>=
          fun wealth => pure (index, wealth)) = _
      rw [hr]
      show (natOf32 "evaluation_components" "component" p.component >>= fun index =>
        ratOf "evaluation_components" "wealth" p.wealthNumerator p.wealthDenominator >>=
          fun wealth => pure (index, wealth)) = _
      rw [natOf32_componentParams hp, (ratOf_componentParams hp).2]
      rfl
    have hinsert : (runtime (codec := codec)).insertEvaluationComponent p raw d = _ :=
      runtimeInsert_apply (add := fun s t => { t with components := t.components ++ [s] }) raw d r
        hr hx
    generalize hd₁ : ({ d with rt := (fun s (t : Emulator.Tables) =>
      { t with components := t.components ++ [s] }) (Holding.stored ⟨r, hx⟩) d.rt } : Db codec) =
        d₁ at hinsert
    have hstep : writeComponentWith runtime e x.1 x.2 raw d = (.ok (), d₁) := by
      simp only [writeComponentWith, bind_apply, ofExcept_apply, hp, next_ok, hinsert, pure_apply]
    obtain ⟨cs, hcs, hvalues, hids, hrest⟩ := writeComponents_apply e raw xs ps' rows' d₁ hps' hrows'
    refine ⟨Holding.stored ⟨r, hx⟩ :: cs, by rw [List.map_cons, hcs],
      by rw [List.map_cons, hvalues], fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · show r.val.evaluationId = _
        rw [hr]
        exact (ratOf_componentParams hp).1
      · exact hids c hc
    · rw [forM_cons_apply, hstep, next_ok, hrest]
      subst hd₁
      show (Except.ok (), ({ d with rt := { d.rt with
        components := d.rt.components ++ [Holding.stored ⟨r, hx⟩] ++ cs } } : Db codec)) = _
      rw [List.append_assoc]
      rfl

/-- An evaluation without verdicts whose parameters are made, under an identity no row of the
database carries, is written as its row and the rows of its components. -/
private theorem writeEvaluation_params {id : StudyId} {e : Evaluation}
    {p : InsertEvaluation.Params}
    {ps : List InsertEvaluationComponent.Params} (raw : Nat → Ticket) (d : Db codec)
    (hp : evaluationParams id e = .ok p)
    (hps : ((List.range e.components.length).zip e.components).mapM
      (fun x => componentParams e x.1 x.2) = .ok ps)
    (hverdicts : e.verdicts = [])
    (hfresh : (d.rt.evaluations.any fun x => x.2.row.val.id == e.id.value) = false)
    (hcomponents : (d.rt.components.any fun c => c.row.val.evaluationId == e.id.value) = false)
    (hstored : (d.rt.verdicts.any fun v => v.row.val.evaluationId == e.id.value) = false) :
    ∃ (h : Holding Emulator.headerOfRow e.header)
      (cs : List (Stored SelectEvaluationComponents.Row (Nat × Rat) Emulator.componentOfRow)),
      h.val.val.id = e.id.value ∧ componentsOf e.id.value (cs.map (·.row)) = .ok e.components ∧
      cs.map (·.value) = (List.range e.components.length).zip e.components ∧
      (∀ c ∈ cs, c.row.val.evaluationId = e.id.value) ∧
      writeEvaluationWith runtime id e raw d =
        (.ok (), { d with rt := { d.rt with
          evaluations := d.rt.evaluations ++ [(id.value, h.stored)]
          components := d.rt.components ++ cs } }) := by
  obtain ⟨hid, hstudy, r, hr, hx⟩ := evaluationOfRows_header_evaluationParams hp
  obtain ⟨rows, hrows, hdecode⟩ := componentsOf_componentParams hps
  have hinsert : (runtime (codec := codec)).insertEvaluation p raw d =
      (.ok ⟨"INSERT 0 1"⟩, { d with rt := { d.rt with
        evaluations := d.rt.evaluations ++ [(p.studyId, Holding.stored ⟨r, hx⟩)] } }) := by
    show lift (fun t : Emulator.Tables =>
      if t.evaluations.any fun x => x.2.row.val.id == p.id then (.ok ⟨"INSERT 0 0"⟩, t)
      else if (t.components.any fun c => c.row.val.evaluationId == p.id) ||
          (t.verdicts.any fun v => v.row.val.evaluationId == p.id) then
        (.error (.writeRefused "insert_evaluation"), t)
      else
        Emulator.insert Emulator.headerOfRow (evaluationData p)
          (fun s t => { t with evaluations := t.evaluations ++ [(p.studyId, s)] }) t) raw d = _
    unfold lift
    simp only [hid, hfresh, hcomponents, hstored, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact runtimeInsert_apply
      (add := fun s t => { t with evaluations := t.evaluations ++ [(p.studyId, s)] }) raw d r hr hx
  generalize hd₁ : ({ d with rt := { d.rt with
    evaluations := d.rt.evaluations ++ [(p.studyId, Holding.stored ⟨r, hx⟩)] } } : Db codec) =
      d₁ at hinsert
  obtain ⟨cs, hcs, hvalues, hids, hrest⟩ := writeComponents_apply e raw _ ps rows d₁ hps hrows
  refine ⟨⟨r, hx⟩, cs, ?_, ?_, hvalues, hids, ?_⟩
  · show r.val.id = _
    rw [hr]
    exact hid
  · rw [hcs]
    exact hdecode
  · have h01 : (("INSERT 0 1" : String) == "INSERT 0 0") = false := by decide
    simp only [writeEvaluationWith, bind_apply, ofExcept_apply, hp, next_ok, hinsert, h01,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hrest, hverdicts, forM_nil_apply]
    subst hd₁
    rw [hstudy]

theorem int32Of_lt (table column : String) {n : Nat} (h : n < 2 ^ 31) :
    int32Of table column n = .ok (Int32.ofNat n) := by
  unfold int32Of Codec.int32OfNat?
  rw [ite_eq_left h]

private theorem evaluationParams_fits (id : StudyId) {e : Evaluation}
    (hn : e.prefixLength < 2 ^ 63) (hq : Fits e.evidence) : ∃ p, evaluationParams id e = .ok p := by
  unfold evaluationParams
  rw [int64Of_lt _ _ hn]
  simp only [ok_bind, checkNumericPair_fits _ _ hq]
  exact ⟨_, rfl⟩

private theorem componentParams_fits (e : Evaluation) :
    ∀ xs : List (Nat × Rat), (∀ x ∈ xs, x.1 < 2 ^ 31 ∧ Fits x.2) →
      ∃ ps, xs.mapM (fun x => componentParams e x.1 x.2) = .ok ps
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨ps, hps⟩ := componentParams_fits e xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨hx, hq⟩ := h x List.mem_cons_self
    obtain ⟨p, hp⟩ : ∃ p, componentParams e x.1 x.2 = .ok p := by
      unfold componentParams
      rw [int32Of_lt _ _ hx]
      simp only [ok_bind, checkNumericPair_fits _ _ hq]
      exact ⟨_, rfl⟩
    exact ⟨p :: ps, by rw [List.mapM_cons, hp, hps]; rfl⟩

/-- An evaluation without verdicts within the limits of its columns, under an identity no row
of the database carries, is written as its row and the rows of its components. -/
theorem writeEvaluationWith_apply {id : StudyId} {e : Evaluation} (raw : Nat → Ticket)
    (d : Db codec) (hn : e.prefixLength < 2 ^ 63) (hq : Fits e.evidence)
    (hlength : e.components.length ≤ 2 ^ 31) (hw : ∀ w ∈ e.components, Fits w)
    (hverdicts : e.verdicts = [])
    (hfresh : (d.rt.evaluations.any fun x => x.2.row.val.id == e.id.value) = false)
    (hcomponents : (d.rt.components.any fun c => c.row.val.evaluationId == e.id.value) = false)
    (hstored : (d.rt.verdicts.any fun v => v.row.val.evaluationId == e.id.value) = false) :
    ∃ (h : Holding Emulator.headerOfRow e.header)
      (cs : List (Stored SelectEvaluationComponents.Row (Nat × Rat) Emulator.componentOfRow)),
      h.val.val.id = e.id.value ∧ componentsOf e.id.value (cs.map (·.row)) = .ok e.components ∧
      cs.map (·.value) = (List.range e.components.length).zip e.components ∧
      (∀ c ∈ cs, c.row.val.evaluationId = e.id.value) ∧
      writeEvaluationWith runtime id e raw d =
        (.ok (), { d with rt := { d.rt with
          evaluations := d.rt.evaluations ++ [(id.value, h.stored)]
          components := d.rt.components ++ cs } }) := by
  obtain ⟨p, hp⟩ := evaluationParams_fits id hn hq
  obtain ⟨ps, hps⟩ := componentParams_fits e ((List.range e.components.length).zip e.components)
    fun x hx => by
      obtain ⟨k, w⟩ := x
      obtain ⟨hk, hmem⟩ := List.of_mem_zip hx
      exact ⟨Nat.lt_of_lt_of_le (List.mem_range.mp hk) hlength, hw w hmem⟩
  exact writeEvaluation_params raw d hp hps hverdicts hfresh hcomponents hstored

private theorem study_inv {r : SelectStudy.Row} {x : Study} (h : studyOfRow r = .ok x) :
    x.id = ⟨r.val.id⟩ ∧ x.status = Status.ofDb r.val.status ∧
      x.terminalEvaluation = r.val.terminalEvaluation.map EvaluationId.mk ∧
      ∀ e : String, studyOfRow ⟨{ r.val with status := .terminal, terminalEvaluation := some e },
        (SelectStudy.specializedPred_iff_validPred _).mp trivial⟩ =
          .ok { x with status := .terminal, terminalEvaluation := some ⟨e⟩ } := by
  unfold studyOfRow at h
  obtain ⟨spec, hspec, h⟩ := bind_ok.mp h
  obtain ⟨d₁, hd₁, h⟩ := bind_ok.mp h
  obtain ⟨d₂, hd₂, h⟩ := bind_ok.mp h
  cases h
  refine ⟨rfl, rfl, rfl, fun e => ?_⟩
  simp only [studyOfRow, hspec, hd₁, hd₂, ok_bind]
  rfl

/-- The one study of a table is found under the identity of its value. -/
theorem find?_study (s : Stored SelectStudy.Row Study studyOfRow) :
    ([s].find? fun x => x.row.val.id == s.value.id.value) = some s := by
  rw [(study_inv s.decodes).1, List.find?_cons, beq_self_eq_true]

/-- The terminal mark of the one study of the database, active and unmarked, is written as
its row made terminal. -/
theorem writeTerminalWith_apply {id : StudyId} {s : Stored SelectStudy.Row Study studyOfRow}
    (e : EvaluationId) (raw : Nat → Ticket) {d : Db codec} (hstudies : d.rt.studies = [s])
    (hid : s.value.id = id) (hactive : s.value.status = .active)
    (hnone : s.value.terminalEvaluation = none) :
    ∃ r : Holding studyOfRow { s.value with status := .terminal, terminalEvaluation := some e },
      writeTerminalWith runtime id e raw d =
        (.ok (), { d with rt := { d.rt with studies := [r.stored] } }) := by
  obtain ⟨hi, hst, hte, hmark⟩ := study_inv s.decodes
  have hrow : s.row.val.id = id.value := by rw [← hid, hi]
  have hrs : s.row.val.status = .active := by
    cases hs : s.row.val.status with
    | active => rfl
    | terminal =>
      rw [hst, hs] at hactive
      cases hactive
  have hrt : s.row.val.terminalEvaluation = none := by
    cases ht : s.row.val.terminalEvaluation with
    | none => rfl
    | some _ =>
      rw [hte, ht] at hnone
      cases hnone
  refine ⟨⟨_, hmark e.value⟩, ?_⟩
  have hmarked : Emulator.mark { id := id.value, terminalEvaluation := e.value } s =
      .ok (Holding.stored ⟨_, hmark e.value⟩) := by
    unfold Emulator.mark
    rw [ite_eq_left (beq_iff_eq.mpr hrow)]
    exact stored_holding _ rfl (hmark e.value)
  have hupdate : (runtime (codec := codec)).markTerminal
      { id := id.value, terminalEvaluation := e.value } raw d =
        (.ok ⟨"UPDATE 1"⟩, { d with rt := { d.rt with
          studies := [Holding.stored ⟨_, hmark e.value⟩] } }) := by
    show lift (Emulator.session.markTerminal { id := id.value, terminalEvaluation := e.value })
      raw d = _
    unfold lift
    simp only [Emulator.session, hstudies, List.any_cons, List.any_nil, hrow, hrs, hrt,
      beq_self_eq_true, Option.isNone_none, Bool.or_false, List.mapM_cons, List.mapM_nil, hmarked,
      ok_bind]
    rfl
  simp only [writeTerminalWith, bind_apply, hupdate, next_ok, beq_self_eq_true, ↓reduceIte,
    pure_apply]

/-- The rows a transition appended are written when each of them is. -/
theorem writeWith_apply {a : Appended} {raw : Nat → Ticket} {d d₁ d₂ d₃ d₄ d₅ : Db codec}
    (hstudies : a.studies = []) (hcharges : a.charges = []) (hexclusions : a.exclusions = [])
    (henrollments : (a.enrollments.forM fun x => writeEnrollmentWith runtime x.1 x.2) raw d =
      (.ok (), d₁))
    (hscores : (a.scores.forM fun x => writeScoreWith runtime x.1 x.2) raw d₁ = (.ok (), d₂))
    (hadmissions : (a.admissions.forM fun x => writeAdmissionWith runtime x.1 x.2) raw d₂ =
      (.ok (), d₃))
    (hevaluations : (a.evaluations.forM fun x => writeEvaluationWith runtime x.1 x.2) raw d₃ =
      (.ok (), d₄))
    (hterminal : (a.terminal.forM fun x => writeTerminalWith runtime x.1 x.2) raw d₄ =
      (.ok (), d₅)) :
    writeWith runtime a raw d = (.ok (), d₅) := by
  simp only [writeWith, bind_apply, hstudies, hcharges, hexclusions, forM_nil_apply, next_ok,
    henrollments, hscores, hadmissions, hevaluations, hterminal]

/-- One program on one row. -/
theorem forM_one_apply {a : α} {f : α → Emu codec Unit} {raw : Nat → Ticket} {d d' : Db codec}
    (h : f a raw d = (.ok (), d')) : [a].forM f raw d = (.ok (), d') := by
  rw [forM_cons_apply, h, next_ok, forM_nil_apply]

/-! Writes of the journal. -/

private theorem natOf_ofNat (t c : String) {n : Nat} (h : n < 2 ^ 63) :
    natOf t c (Int64.ofNat n) = .ok n :=
  natOf_ok.mpr (Codec.natOfInt64?_ofNat h)

/-- The record of the columns of an allocation and a text of the data of its offer. -/
private theorem recordOf_text (t : String) {a : AllocationRecord} {text : String}
    (hs : a.sourceIdx < 2 ^ 63) (hp : a.allocationPrefix < 2 ^ 63) (hd : a.deliveryCount < 2 ^ 63)
    (htext : dataOfText? text = .ok a.offer.data) :
    recordOf t a.offer.unit.value (Int64.ofNat a.sourceIdx) (Int64.ofNat a.allocationPrefix)
      (Int64.ofNat a.deliveryCount) text = .ok a := by
  simp only [recordOf, natOf_ofNat _ _ hs, natOf_ofNat _ _ hp, natOf_ofNat _ _ hd, htext]
  rfl

private theorem firstFailing_two {a b : Bool} {x y : String} (ha : a = true) (hb : b = true) :
    firstFailing [(a, x), (b, y)] = none := by
  subst ha hb
  rfl

private theorem firstFailing_three {a b c : Bool} {x y z : String} (ha : a = true)
    (hb : b = true) (hc : c = true) : firstFailing [(a, x), (b, y), (c, z)] = none := by
  subst ha hb hc
  rfl

/-- A release of a unit no release names is written under the next position. -/
theorem writeReleaseWith_apply (raw : Nat → Ticket) (d : Db codec) (unit : UnitId) {n : Nat}
    (hseq : nextKey (d.tables.releases.map (·.1)) = n) (hn : n < 2 ^ 63)
    (hkey : (d.releases.all fun y => y.value.1 != n) = true)
    (hunit : (d.releases.all fun y => y.value.2 != unit) = true) :
    ∃ r : Holding releaseOfRow (n, unit),
      writeReleaseWith session d.tables unit raw d =
        (.ok (), { d with releases := d.releases ++ [r.stored] }) := by
  have hparams : releaseParams n unit = .ok { seq := Int64.ofNat n, unitId := unit.value } := by
    unfold releaseParams
    rw [int64Of_lt _ _ hn]
    rfl
  obtain ⟨r, hr, hx⟩ := releaseOfRow_releaseParams hparams
  refine ⟨⟨r, hx⟩, ?_⟩
  have hinsert : (session (codec := codec)).insertProtocolRelease
      { seq := Int64.ofNat n, unitId := unit.value } raw d =
        (.ok ⟨"INSERT 0 1"⟩, { d with releases := d.releases ++ [Holding.stored ⟨r, hx⟩] }) := by
    simp only [session]
    exact insert_apply raw d r hr hx (firstFailing_two hkey hunit)
  simp only [writeReleaseWith, bind_apply, ofExcept_apply, hseq, hparams, next_ok, hinsert,
    pure_apply]

/-- A delivery of a stored study, the first of its unit and arm there, is written under the
next position. -/
theorem writeDeliveryWith_apply (raw : Nat → Ticket) (d : Db codec) (x : Delivery O) {n : Nat}
    (hseq : nextKey (d.tables.deliveries.map (·.1)) = n) (hn : n < 2 ^ 63)
    (hkey : (d.deliveries.all fun y => y.value.1 != n) = true)
    (hfirst : (d.deliveries.all fun y =>
      !(y.value.2.study == x.study && y.value.2.unit == x.unit && y.value.2.arm == x.arm)) = true)
    (hstudy : (d.rt.studies.any fun y => y.value.id == x.study) = true) :
    ∃ r : Holding (deliveryOfRow codec) (n, x),
      writeDeliveryWith session codec d.tables x raw d =
        (.ok (), { d with deliveries := d.deliveries ++ [r.stored] }) := by
  obtain ⟨p, hparams⟩ : ∃ p, deliveryParams codec n x = .ok p := by
    unfold deliveryParams
    rw [int64Of_lt _ _ hn]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, hx⟩ := deliveryOfRow_deliveryParams hparams
  refine ⟨⟨r, hx⟩, ?_⟩
  have hinsert : (session (codec := codec)).insertProtocolDelivery p raw d =
      (.ok ⟨"INSERT 0 1"⟩, { d with deliveries := d.deliveries ++ [Holding.stored ⟨r, hx⟩] }) := by
    simp only [session]
    exact insert_apply raw d r hr hx (firstFailing_three hkey hfirst hstudy)
  simp only [writeDeliveryWith, bind_apply, ofExcept_apply, hseq, hparams, next_ok, hinsert,
    pure_apply]

/-- The allocation of a study at a stored offer, the first of its unit in the study, is
written under the next ordinal, joined with the data of the offer, and its commitment under the
next position, joined with the allocation. -/
theorem writeAllocationWith_apply (raw : Nat → Ticket) (d : Db codec) (id : StudyId)
    (a : AllocationRecord) {k n : Nat}
    {o : Stored SelectProtocolOffers.Row (Nat × Offer) offerOfRow}
    (hordinal : nextKey ((d.tables.allocations id).map (·.1)) = k)
    (hseq : nextKey (d.tables.commitments.map (·.1)) = n) (hk : k < 2 ^ 63) (hn : n < 2 ^ 63)
    (hs : a.sourceIdx < 2 ^ 63) (hp : a.allocationPrefix < 2 ^ 63) (hd : a.deliveryCount < 2 ^ 63)
    (hoffer : (d.offers.filter fun o => o.value.1 == a.sourceIdx) = [o])
    (hvalue : o.value.2 = a.offer)
    (hkey : (d.allocations.all fun y => !(y.value.1 == id && y.value.2.1 == k)) = true)
    (hunit : (d.allocations.all fun y =>
      !(y.value.1 == id && y.value.2.2.offer.unit == a.offer.unit)) = true)
    (hstudy : (d.studies.any fun y => y.value.1 == id) = true)
    (hposition : (d.commitments.all fun y => y.value.1 != n) = true) :
    ∃ (x : Holding allocationOfRow (id, k, a))
      (c : Holding commitmentOfRow (n, id, .allocation a)),
      writeAllocationWith session d.tables id a raw d =
        (.ok (), { d with
          allocations := d.allocations ++ [x.stored]
          commitments := d.commitments ++ [c.stored] }) := by
  have htext : dataOfText? o.row.val.data = .ok a.offer.data := by
    rw [← hvalue]
    exact offer_inv o.decodes
  obtain ⟨q, hq, rfl⟩ : ∃ q, allocationParams id k a = .ok q ∧
      q = ⟨id.value, Int64.ofNat k, a.offer.unit.value, Int64.ofNat a.sourceIdx,
        Int64.ofNat a.allocationPrefix, Int64.ofNat a.deliveryCount⟩ := by
    unfold allocationParams
    rw [int64Of_lt _ _ hk, int64Of_lt _ _ hs, int64Of_lt _ _ hp, int64Of_lt _ _ hd]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨r₀, hr₀, hx₀⟩ := allocationOfRow_allocationParams hq
  have hvalid : SelectProtocolAllocations.ValidPred
      ⟨id.value, Int64.ofNat k, a.offer.unit.value, Int64.ofNat a.sourceIdx,
        Int64.ofNat a.allocationPrefix, Int64.ofNat a.deliveryCount, o.row.val.data⟩ := by
    have h := (SelectProtocolAllocations.specializedPred_iff_validPred r₀.val).mpr r₀.property
    rw [hr₀] at h
    exact (SelectProtocolAllocations.specializedPred_iff_validPred _).mp h
  have hx : allocationOfRow ⟨_, hvalid⟩ = .ok (id, k, a) := by
    rw [← hx₀]
    exact allocationOfRow_congr (by rw [hr₀]) (by rw [hr₀]) (by rw [hr₀]) (by rw [hr₀])
      (by rw [hr₀]) (by rw [hr₀]) (by rw [hr₀, htext]; exact (dataOfText?_dataToText _).symm)
  have hsource : natOf "protocol_allocations" "source_idx" (Int64.ofNat a.sourceIdx) =
      .ok a.sourceIdx := natOf_ofNat _ _ hs
  have hinsert : (session (codec := codec)).insertProtocolAllocation
      ⟨id.value, Int64.ofNat k, a.offer.unit.value, Int64.ofNat a.sourceIdx,
        Int64.ofNat a.allocationPrefix, Int64.ofNat a.deliveryCount⟩ raw d =
      (.ok ⟨"INSERT 0 1"⟩,
        { d with allocations := d.allocations ++ [Holding.stored ⟨⟨_, hvalid⟩, hx⟩] }) := by
    simp only [session, hsource, hoffer]
    exact insert_apply raw d ⟨_, hvalid⟩ rfl hx (firstFailing_three hkey hunit hstudy)
  obtain ⟨p, hparams, rfl⟩ : ∃ p, commitmentParams n id (.allocation a) k = .ok p ∧
      p = ⟨Int64.ofNat n, id.value, "allocation", none, some (Int64.ofNat k)⟩ := by
    simp only [commitmentParams, int64Of_lt _ _ hn, int64Of_lt _ _ hk, ok_bind]
    exact ⟨_, rfl, rfl⟩
  have hc : commitmentOfRow ⟨⟨some (Int64.ofNat n), some id.value, some "allocation", none,
      some (Int64.ofNat k), some a.offer.unit.value, some (Int64.ofNat a.sourceIdx),
      some (Int64.ofNat a.allocationPrefix), some (Int64.ofNat a.deliveryCount),
      some o.row.val.data⟩, (SelectProtocolCommitments.specializedPred_iff_validPred _).mp trivial⟩ =
        .ok (n, id, .allocation a) := by
    simp only [commitmentOfRow, natOf_ofNat _ _ hn, recordOf_text _ hs hp hd htext]
    rfl
  have hnone : (d.allocations.filter fun y =>
      y.value.1 == (⟨id.value⟩ : StudyId) && y.value.2.1 == k) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy h => by
      have h' := List.all_eq_true.mp hkey y hy
      rw [show (y.value.1 == id && y.value.2.1 == k) = true from h] at h'
      exact absurd h' (by decide)
  have hjoined : joinedOf
      ({ d with allocations := d.allocations ++
        [Holding.stored (⟨⟨_, hvalid⟩, hx⟩ : Holding allocationOfRow (id, k, a))] } : Db codec)
      ⟨Int64.ofNat n, id.value, "allocation", none, some (Int64.ofNat k)⟩ =
        .ok ⟨some a.offer.unit.value, some (Int64.ofNat a.sourceIdx),
          some (Int64.ofNat a.allocationPrefix), some (Int64.ofNat a.deliveryCount),
          some o.row.val.data⟩ := by
    have hfilter : ((d.allocations ++
        [Holding.stored (⟨⟨_, hvalid⟩, hx⟩ : Holding allocationOfRow (id, k, a))]).filter fun y =>
        y.value.1 == (⟨id.value⟩ : StudyId) && y.value.2.1 == k) =
          [Holding.stored (⟨⟨_, hvalid⟩, hx⟩ : Holding allocationOfRow (id, k, a))] := by
      rw [List.filter_append, hnone, List.nil_append, List.filter_cons, List.filter_nil,
        ite_eq_left (by simp)]
    simp only [joinedOf, Codec.natOfInt64?_ofNat hk, hfilter]
  refine ⟨⟨⟨_, hvalid⟩, hx⟩, ⟨_, hc⟩, ?_⟩
  generalize hd₁ : ({ d with allocations := d.allocations ++
    [Holding.stored (⟨⟨_, hvalid⟩, hx⟩ : Holding allocationOfRow (id, k, a))] } : Db codec) = d₁
    at hinsert hjoined
  have hcommit : (session (codec := codec)).insertProtocolCommitment
      ⟨Int64.ofNat n, id.value, "allocation", none, some (Int64.ofNat k)⟩ raw d₁ =
      (.ok ⟨"INSERT 0 1"⟩, { d₁ with commitments := d₁.commitments ++ [Holding.stored ⟨_, hc⟩] }) := by
    simp only [session, hjoined]
    refine insert_apply raw d₁ _ rfl hc (firstFailing_two ?_ ?_)
    · subst hd₁
      exact hposition
    · subst hd₁
      exact hstudy
  simp only [writeAllocationWith, writeCommitmentWith, bind_apply, ofExcept_apply, hordinal, hseq,
    hq, hparams, next_ok, hinsert, hcommit, pure_apply]
  subst hd₁
  rfl

/-! Moves. -/

theorem ops_apply (s : Unit) : (backend (codec := codec)).ops s = session := rfl

theorem toSqlSession_session : (session (codec := codec)).toSqlSession = runtime := rfl

/-- A move other than `inspect` runs in a writing transaction. -/
theorem runMoveWith_writing {A : Authority O} {move : Move O}
    (h : ∀ id, move ≠ .actor (.inspect id)) :
    runMoveWith backend A codec move =
      (backend (codec := codec)).transact false (writeMoveWith backend A codec move) := by
  cases move with
  | actor a => cases a <;> first | rfl | exact absurd rfl (h _)
  | trusted t => rfl

/-- A move the protocol plans as a journal update returns `done` and writes the update. -/
theorem runMove_local {A : Authority O} {move : Move O} {raw : Nat → Ticket} {d d₁ : Db codec}
    {st : Store} {j : Journal O} (hmove : ∀ id, move ≠ .actor (.inspect id))
    (hindexed : d.tables.indexed = true)
    (hload : loadForWith runtime move raw d = (.ok st, d))
    (hplan : planOn (backend (codec := codec)) A st d.tables.journal move = .localUpdate j)
    (hpersist : persistWith session codec d.tables move .done j raw d = (.ok (), d₁)) :
    runMoveWith backend A codec move raw d = (.ok .done, d₁) := by
  rw [runMoveWith_writing hmove]
  refine transact_ok ?_
  simp only [writeMoveWith, ops_apply, toSqlSession_session, bind_apply, lockWith_apply, next_ok,
    loadTablesWith_apply raw d hindexed, hload, hplan, executeWith, pure_apply, hpersist]

/-- A move the protocol plans as an operation of the runtime returns the reply its plan makes
of the result of the operation and the store loaded after it, and writes the journal the plan
returns. -/
theorem runMove_call {A : Authority O} {move : Move O} {raw : Nat → Ticket}
    {d d₁ d₂ : Db codec} {st after : Store} {γ : Type}
    {op : SessionRuntime (backend (codec := codec)).toSqlBackend A.host γ}
    {finish : γ → Store → Reply × Journal O} {x : γ}
    (hmove : ∀ id, move ≠ .actor (.inspect id)) (hindexed : d.tables.indexed = true)
    (hload : loadForWith runtime move raw d = (.ok st, d))
    (hplan : planOn backend A st d.tables.journal move = .call op finish)
    (hop : op () raw d = (.ok x, d₁))
    (hafter : loadAfterWith runtime move st raw d₁ = (.ok after, d₁))
    (hpersist : persistWith session codec d.tables move (finish x after).1 (finish x after).2 raw
      d₁ = (.ok (), d₂)) :
    runMoveWith backend A codec move raw d = (.ok (finish x after).1, d₂) := by
  rw [runMoveWith_writing hmove]
  refine transact_ok ?_
  simp only [writeMoveWith, ops_apply, toSqlSession_session, bind_apply, lockWith_apply, next_ok,
    loadTablesWith_apply raw d hindexed, hload, hplan, executeWith, hop, hafter, pure_apply,
    hpersist]

/-- A move the protocol plans as a drain returns `done` when each unit is admitted. -/
theorem runMove_drain {A : Authority O} {move : Move O} {raw : Nat → Ticket}
    {d d₁ d₂ : Db codec} {st : Store} {id : StudyId} {es : List Enrollment}
    (hmove : ∀ id, move ≠ .actor (.inspect id)) (hindexed : d.tables.indexed = true)
    (hload : loadForWith runtime move raw d = (.ok st, d))
    (hplan : planOn (backend (codec := codec)) A st d.tables.journal move = .drain id es)
    (hdrain : (es.forM (settleWith backend A () id)) raw d = (.ok (), d₁))
    (hpersist : persistWith session codec d.tables move .done d.tables.journal raw d₁ =
      (.ok (), d₂)) :
    runMoveWith backend A codec move raw d = (.ok .done, d₂) := by
  rw [runMoveWith_writing hmove]
  refine transact_ok ?_
  simp only [writeMoveWith, ops_apply, toSqlSession_session, bind_apply, lockWith_apply, next_ok,
    loadTablesWith_apply raw d hindexed, hload, hplan, executeWith, hdrain, pure_apply, hpersist]

/-! The operations of the runtime on the session. -/

/-- An identity is made of the three tickets of the tape from the number drawn. -/
theorem identityWith_apply (raw : Nat → Ticket) (d : Db codec) :
    (identityWith : Emu codec String) raw d =
      (.ok (uuidOfTickets (raw d.drawn) (raw (d.drawn + 1)) (raw (d.drawn + 2))),
        { d with drawn := d.drawn + 3 }) := by
  simp only [identityWith, bind_apply, draw_apply, next_ok, pure_apply]

private theorem checkEvaluationIdWith_db (x : EvaluationId) (raw : Nat → Ticket) (d : Db codec) :
    (checkEvaluationIdWith runtime x raw d).2 = d := by
  obtain ⟨r, sel⟩ : ∃ r, (runtime (codec := codec)).selectEvaluationId { id := x.value } raw d =
      (.ok r, d) := ⟨_, rfl⟩
  simp only [checkEvaluationIdWith, bind_apply, sel, next_ok]
  split <;> rfl

/-- A resumption of a stored study consumes the three tickets of an identity and writes
nothing. -/
theorem resumeWith_apply {host : Host O} {id : StudyId} {st : Store} (raw : Nat → Ticket)
    (d : Db codec)
    (hload : loadLockedWith runtime id true raw { d with drawn := d.drawn + 3 } =
      (.ok (id, st), { d with drawn := d.drawn + 3 })) :
    (resumeWith (backend (codec := codec)).toSqlBackend host id raw d).2 =
      { d with drawn := d.drawn + 3 } := by
  have hbody : ∀ evalId, (resumeIn runtime host id evalId raw { d with drawn := d.drawn + 3 }).2 =
      { d with drawn := d.drawn + 3 } := by
    intro evalId
    simp only [resumeIn, bind_apply, hload, next_ok, resumeLoadedWith, ofExcept_apply]
    cases (st.resume host id evalId).mapError Error.refused with
    | error e => rfl
    | ok e =>
      rw [next_ok]
      split
      · have h := checkEvaluationIdWith_db e.id raw { d with drawn := d.drawn + 3 }
        rw [bind_apply]
        cases hc : checkEvaluationIdWith runtime e.id raw { d with drawn := d.drawn + 3 } with
        | mk r d' =>
          rw [hc] at h
          cases r <;> exact h
      · rfl
  show (((identityWith : Emu codec String) >>= fun evalId =>
    (backend (codec := codec)).transact true fun _ => resumeIn runtime host id ⟨evalId⟩) raw d).2 =
      _
  rw [bind_apply, identityWith_apply, next_ok]
  refine (congrArg Prod.snd (transact_snapshot (fun _ => resumeIn (runtime (codec := codec)) host
    id ⟨uuidOfTickets (raw d.drawn) (raw (d.drawn + 1)) (raw (d.drawn + 2))⟩) raw
    { d with drawn := d.drawn + 3 })).trans ?_
  simp only [hbody]

/-- An evaluation returns the evaluation of its transition on the rows the load returns, and
writes the rows the transition appended. -/
theorem evaluateIn_apply {host : Host O} {id i : StudyId} {verdicts : List Verdict}
    {evalId : EvaluationId} {raw : Nat → Ticket} {d d' : Db codec} {st st' : Store}
    {e : Evaluation}
    (hload : loadLockedWith (runtime (codec := codec)) id false raw d = (.ok (i, st), d))
    (hevaluate : st.evaluate host i (sortVerdicts verdicts) evalId = .ok (e, st'))
    (hwrite : writeWith (runtime (codec := codec)) (appended st st') raw d = (.ok (), d')) :
    evaluateIn runtime host id verdicts evalId raw d = (.ok e, d') := by
  simp only [evaluateIn, bind_apply, hload, next_ok, hevaluate, hwrite, pure_apply]

/-- A settlement of a unit the transition admits writes the rows the transition appended. -/
theorem settleWith_apply {A : Authority O} {id i : StudyId} {e : Enrollment}
    {raw : Nat → Ticket} {d d' : Db codec} {st st' : Store}
    (hload : loadLockedWith (runtime (codec := codec)) id false raw d = (.ok (i, st), d))
    (hadmit : st.admit A.host i e.unit = .ok (none, st'))
    (hwrite : writeWith (runtime (codec := codec)) (appended st st') raw d = (.ok (), d')) :
    settleWith backend A () id e raw d = (.ok (), d') := by
  have hop : (Runtime.admit id e.unit :
      SessionRuntime (backend (codec := codec)).toSqlBackend A.host _) () raw d = (.ok none, d') :=
    studyOpIn_apply hload hadmit hwrite
  simp only [settleWith, bind_apply, hop, next_ok, pure_apply]

/-! The moves of the protocol. -/

/-- A request for enrollment at an open offer of a stored study returns the enrollment of the
transition under the ticket of the tape at the number drawn, and writes its row, its
allocation and its commitment. -/
theorem runMove_requestEnrollment {A : Authority O} {id : StudyId} {unit : UnitId} {idx : Nat}
    {data : EnrollmentData} {raw : Nat → Ticket} {d d₁ d₂ : Db codec} {st st' : Store} {s : Study}
    {info : StudyMeta} {e : Enrollment} (hindexed : d.tables.indexed = true)
    (hload : ∀ n, loadLockedWith runtime id false raw { d with drawn := n } =
      (.ok (id, st), { d with drawn := n }))
    (hs : st.study id = some s) (hinfo : d.tables.journal.meta id = some info)
    (hopen : info.paused = false ∧ info.sourceStart ≤ idx ∧
      d.tables.journal.offers[idx]? = some ⟨unit, data⟩ ∧
      (∀ a ∈ info.allocations, a.sourceIdx < idx) ∧ unit ∉ d.tables.journal.released)
    (henroll : st.enroll A.host id unit data (raw d.drawn) = .ok (e, st'))
    (hwrite : writeWith runtime (appended st st') raw { d with drawn := d.drawn + 1 } =
      (.ok (), d₁))
    (hpersist : writeAllocationWith session d.tables id
      ⟨⟨unit, data⟩, idx, (inputs st s).length, d.tables.journal.deliveries.length⟩ raw d₁ =
        (.ok (), d₂)) :
    runMoveWith backend A codec (.actor (.requestEnrollment id unit idx data)) raw d =
      (.ok (.enrolled e), d₂) := by
  refine runMove_call (op := Runtime.enroll id unit data)
    (finish := fun e _ => (.enrolled e,
      d.tables.journal.allocate id info ⟨unit, data⟩ idx (inputs st s).length))
    (x := e) (after := st) (d₁ := d₁) (by intro _ h; cases h) hindexed
    (loadCanonicalWith_apply (hload d.drawn)) ?_ ?_ rfl ?_
  · show actorPlan st d.tables.journal (.requestEnrollment id unit idx data) = _
    rw [actorPlan, hs, hinfo]
    exact ite_eq_left hopen
  · show ((TicketSource.draw : Emu codec Ticket) >>= fun ticket =>
      studyOpIn runtime A.host id fun host id st => st.enroll host id unit data ticket) raw d = _
    rw [bind_apply, draw_apply, next_ok]
    exact studyOpIn_apply (hload _) henroll hwrite
  · have hlast : ((d.tables.journal.allocate id info ⟨unit, data⟩ idx (inputs st s).length).meta
        id).bind (·.allocations.getLast?) =
          some ⟨⟨unit, data⟩, idx, (inputs st s).length, d.tables.journal.deliveries.length⟩ := by
      simp [Journal.allocate, Journal.setMeta]
    simp only [persistWith, hlast]
    exact hpersist

/-- A release of a unit not yet released returns `done` and writes the release. -/
theorem runMove_release {A : Authority O} {unit : UnitId} {raw : Nat → Ticket}
    {d d₁ : Db codec} (hindexed : d.tables.indexed = true)
    (hfresh : unit ∉ d.tables.journal.released)
    (hpersist : writeReleaseWith session d.tables unit raw d = (.ok (), d₁)) :
    runMoveWith backend A codec (.trusted (.release unit)) raw d = (.ok .done, d₁) := by
  refine runMove_local (j := d.tables.journal.releaseUnit unit) (st := Store.initial [])
    (by intro _ h; cases h) hindexed rfl rfl ?_
  show (if unit ∈ d.tables.journal.released then pure ()
    else writeReleaseWith session d.tables unit) raw d = _
  rw [ite_eq_right hfresh]
  exact hpersist

/-- A first finalization of the outcome of a released unit the study accepts returns `done`,
and writes the score of the transition and the delivery. -/
theorem runMove_finalizeOutcome {A : Authority O} {id : StudyId} {unit : UnitId}
    {arm : Option Arm} {outcome : O} {raw : Nat → Ticket} {d d₁ d₂ : Db codec} {st st' : Store}
    {s : Study} {e : Enrollment} (hindexed : d.tables.indexed = true)
    (hload : loadLockedWith runtime id false raw d = (.ok (id, st), d))
    (hs : st.study id = some s) (he : st.enrollment id unit = some e)
    (hreleased : unit ∈ d.tables.journal.released) (haccepts : accepts st s e arm = true)
    (hfirst : d.tables.journal.deliveredOutcomes id unit arm = none)
    (hscore : st.score A.host id unit (scoreArm s.specification.design arm)
      (A.host.valuation.value outcome) = .ok st')
    (hwrite : writeWith runtime (appended st st') raw d = (.ok (), d₁))
    (hpersist : writeDeliveryWith session codec d.tables ⟨⟨unit, arm, outcome⟩, id⟩ raw d₁ =
      (.ok (), d₂)) :
    runMoveWith backend A codec (.trusted (.finalizeOutcome id unit arm outcome)) raw d =
      (.ok .done, d₂) := by
  refine runMove_call
    (op := Runtime.score id unit (scoreArm s.specification.design arm)
      (A.host.valuation.value outcome))
    (finish := fun _ _ => (.done, d.tables.journal.record id ⟨unit, arm, outcome⟩))
    (x := ()) (after := st) (d₁ := d₁) (by intro _ h; cases h) hindexed
    (loadCanonicalWith_apply hload) ?_ ?_ rfl ?_
  · show finalizePlan A st d.tables.journal id ⟨unit, arm, outcome⟩ = _
    simp only [finalizePlan, hs, he, hreleased, haccepts, hfirst, and_self, ↓reduceIte,
      Option.isSome_none, Bool.false_eq_true]
  · exact studyOpIn_apply hload (by rw [hscore]; rfl) hwrite
  · show (if (d.tables.journal.deliveredOutcomes id unit arm).isSome then pure ()
      else writeDeliveryWith session codec d.tables ⟨⟨unit, arm, outcome⟩, id⟩) raw d₁ = _
    rw [hfirst]
    exact hpersist

/-- A settlement of a stored study returns `done` when each unit of its ready prefix is
admitted. -/
theorem runMove_settlePrefix {A : Authority O} {id : StudyId} {raw : Nat → Ticket}
    {d d₁ : Db codec} {st : Store} {s : Study} (hindexed : d.tables.indexed = true)
    (hload : loadLockedWith runtime id false raw d = (.ok (id, st), d))
    (hs : st.study id = some s)
    (hdrain : ((readyPrefix st s).forM (settleWith backend A () id)) raw d = (.ok (), d₁)) :
    runMoveWith backend A codec (.trusted (.settlePrefix id)) raw d = (.ok .done, d₁) := by
  refine runMove_drain (id := id) (es := readyPrefix st s) (by intro _ h; cases h) hindexed
    (loadCanonicalWith_apply hload) ?_ hdrain rfl
  show trustedPlan A st d.tables.journal (.settlePrefix id) = _
  rw [trustedPlan, hs]

/-- A submission of verdicts on a stored study returns the status of the study after the
evaluation of the transition under the identity of the three tickets of the tape from the
number drawn, with the evaluation and the receipt of the study loaded after it, and writes the
rows the transition appended. -/
theorem runMove_submitVerdicts {A : Authority O} {id : StudyId} {verdicts : List Verdict}
    {raw : Nat → Ticket} {d d₁ : Db codec} {st st' after : Store} {e : Evaluation} {s s' : Study}
    (hindexed : d.tables.indexed = true)
    (hload : ∀ n, loadLockedWith runtime id false raw { d with drawn := n } =
      (.ok (id, st), { d with drawn := n }))
    (hs : st.study id = some s)
    (hevaluate : st.evaluate A.host id (sortVerdicts verdicts)
      ⟨uuidOfTickets (raw d.drawn) (raw (d.drawn + 1)) (raw (d.drawn + 2))⟩ = .ok (e, st'))
    (hwrite : writeWith runtime (appended st st') raw { d with drawn := d.drawn + 3 } =
      (.ok (), d₁))
    (hafter : loadLockedWith runtime id true raw d₁ = (.ok (id, after), d₁))
    (hs' : after.study id = some s') :
    runMoveWith backend A codec (.actor (.submitVerdicts id verdicts)) raw d =
      (.ok (.status id s'.status (some e) (issueReceipt s' (after.evaluations id))), d₁) := by
  have hplan : planOn (backend (codec := codec)) A st d.tables.journal
      (.actor (.submitVerdicts id verdicts)) =
        .call (Runtime.evaluate id verdicts) fun e after =>
          match after.study id with
          | some s =>
            (.status id s.status (some e) (issueReceipt s (after.evaluations id)),
              d.tables.journal)
          | none => (.done, d.tables.journal) := by
    show actorPlan st d.tables.journal (.submitVerdicts id verdicts) = _
    rw [actorPlan, hs]
    rfl
  have hop : (Runtime.evaluate id verdicts :
      SessionRuntime (backend (codec := codec)).toSqlBackend A.host _) () raw d = (.ok e, d₁) := by
    show ((identityWith : Emu codec String) >>= fun evalId =>
      evaluateIn runtime A.host id verdicts ⟨evalId⟩) raw d = _
    rw [bind_apply, identityWith_apply, next_ok]
    exact evaluateIn_apply (hload _) hevaluate hwrite
  have h := runMove_call (move := .actor (.submitVerdicts id verdicts)) (after := after)
    (by intro _ h; cases h) hindexed (loadCanonicalWith_apply (hload d.drawn)) hplan hop
    (loadCanonicalWith_apply hafter) rfl
  simp only [hs'] at h
  exact h

end Forward

end ProtocolEmulator
