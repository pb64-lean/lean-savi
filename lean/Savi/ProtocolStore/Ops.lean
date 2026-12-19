import Savi.ProtocolStore.Codec

/-!
# Protocol moves over checked queries

One protocol move as one transaction of a backend of checked queries: the
journal of `Savi.Protocol` in the protocol tables beside the store of the
runtime. A writing move takes the protocol lock, loads the journal and the
study it names, runs the plan of `Savi.Protocol.plan` on the session and
writes the rows of the store and of the journal before it commits; a refusal
or a failure rolls both back. `inspect` reads on one snapshot.
-/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

/-- The checked queries of the runtime and of the protocol on one session,
as programs of `m`. -/
structure ProtocolSqlSession (m : Type → Type) extends SqlSession m where
  /-- `lock_protocol.sql`. -/
  lockProtocol : LockProtocol.Params → m (Option LockProtocol.Row)
  /-- `select_protocol_offers.sql`. -/
  selectProtocolOffers : SelectProtocolOffers.Params → m (Array SelectProtocolOffers.Row)
  /-- `select_protocol_releases.sql`. -/
  selectProtocolReleases : SelectProtocolReleases.Params → m (Array SelectProtocolReleases.Row)
  /-- `select_protocol_studies.sql`. -/
  selectProtocolStudies : SelectProtocolStudies.Params → m (Array SelectProtocolStudies.Row)
  /-- `select_protocol_allocations.sql`. -/
  selectProtocolAllocations :
    SelectProtocolAllocations.Params → m (Array SelectProtocolAllocations.Row)
  /-- `select_protocol_commitments.sql`. -/
  selectProtocolCommitments :
    SelectProtocolCommitments.Params → m (Array SelectProtocolCommitments.Row)
  /-- `select_protocol_deliveries.sql`. -/
  selectProtocolDeliveries :
    SelectProtocolDeliveries.Params → m (Array SelectProtocolDeliveries.Row)
  /-- `insert_protocol_offer.sql`. -/
  insertProtocolOffer : InsertProtocolOffer.Params → m Pgx.Typed.CommandResult
  /-- `insert_protocol_release.sql`. -/
  insertProtocolRelease : InsertProtocolRelease.Params → m Pgx.Typed.CommandResult
  /-- `insert_protocol_study.sql`. -/
  insertProtocolStudy : InsertProtocolStudy.Params → m Pgx.Typed.CommandResult
  /-- `update_protocol_paused.sql`. -/
  updateProtocolPaused : UpdateProtocolPaused.Params → m Pgx.Typed.CommandResult
  /-- `insert_protocol_allocation.sql`. -/
  insertProtocolAllocation : InsertProtocolAllocation.Params → m Pgx.Typed.CommandResult
  /-- `insert_protocol_commitment.sql`. -/
  insertProtocolCommitment : InsertProtocolCommitment.Params → m Pgx.Typed.CommandResult
  /-- `insert_protocol_delivery.sql`. -/
  insertProtocolDelivery : InsertProtocolDelivery.Params → m Pgx.Typed.CommandResult

/-- A backend of the protocol over checked queries: its sessions, the
queries of a session and its transactions. -/
structure ProtocolSqlBackend (m : Type → Type) where
  /-- The sessions a transaction runs on. -/
  Session : Type
  /-- The queries of a session. -/
  ops : Session → ProtocolSqlSession m
  /-- Runs the body in one transaction on a session: on a read-only snapshot,
  or committing what the body wrote when it returns. -/
  transact : {α : Type} → (readOnly : Bool) → (Session → m α) → m α

/-- The backend of the runtime on the same sessions and transactions. -/
def ProtocolSqlBackend.toSqlBackend {m : Type → Type} (sql : ProtocolSqlBackend m) :
    SqlBackend m where
  Session := sql.Session
  ops s := (sql.ops s).toSqlSession
  transact := sql.transact

/-! ### The journal as tables -/

/-- The rows of the protocol tables: offers, releases, commitments and
deliveries in the order of their keys, the row of each study and the
allocations of each study in the order of their ordinals. -/
structure Tables (O : Type) where
  /-- `savi.protocol_offers`: the source index and the offer. -/
  offers : List (Nat × Offer) := []
  /-- `savi.protocol_releases`: the position and the unit. -/
  releases : List (Nat × UnitId) := []
  /-- `savi.protocol_studies`: the source start and the pause flag of a study. -/
  studies : StudyId → Option (Nat × Bool) := fun _ => none
  /-- `savi.protocol_allocations`: the ordinals and the records of a study. -/
  allocations : StudyId → List (Nat × AllocationRecord) := fun _ => []
  /-- `savi.protocol_commitments`: the position, the study and the commitment. -/
  commitments : List (Nat × StudyId × Commitment) := []
  /-- `savi.protocol_deliveries`: the position and the delivery. -/
  deliveries : List (Nat × Delivery O) := []

variable {O : Type}

/-- The journal the tables hold. -/
def Tables.journal (t : Tables O) : Journal O where
  offers := t.offers.map (·.2)
  commitments := t.commitments.map (·.2)
  «meta» id := (t.studies id).map fun r =>
    { sourceStart := r.1, paused := r.2, allocations := (t.allocations id).map (·.2) }
  released := t.releases.map (·.2)
  deliveries := t.deliveries.map (·.2)

/-- Every offer is stored under its position. -/
def Tables.indexed (t : Tables O) : Bool :=
  Decidable.decide (t.offers.map (·.1) = List.range t.offers.length)

/-- A key beyond the given keys: their count when they are dense from 0. -/
def nextKey (keys : List Nat) : Nat := keys.foldl (fun n k => max n (k + 1)) 0

/-- The decoded rows of the protocol tables, each in the order of its select. -/
structure Rows (O : Type) where
  /-- `select_protocol_offers.sql`. -/
  offers : List (Nat × Offer)
  /-- `select_protocol_releases.sql`. -/
  releases : List (Nat × UnitId)
  /-- `select_protocol_studies.sql`. -/
  studies : List (StudyId × Nat × Bool)
  /-- `select_protocol_allocations.sql`. -/
  allocations : List (StudyId × Nat × AllocationRecord)
  /-- `select_protocol_commitments.sql`. -/
  commitments : List (Nat × StudyId × Commitment)
  /-- `select_protocol_deliveries.sql`. -/
  deliveries : List (Nat × Delivery O)

/-- The tables of decoded rows: the row of a study the first with its
identity, its allocations those with its identity in row order. -/
def Rows.tables (r : Rows O) : Tables O where
  offers := r.offers
  releases := r.releases
  studies id := (r.studies.find? fun x => Decidable.decide (x.1 = id)).map (·.2)
  allocations id := (r.allocations.filter fun x => Decidable.decide (x.1 = id)).map (·.2)
  commitments := r.commitments
  deliveries := r.deliveries

/-! ### Refusals -/

/-- The failure that rolls back a move the protocol refuses before any effect. -/
def refusedPolicy : Store.Error := .writeRefused "protocol_policy"

/-- The refusal a failure of a move reports, when it is one: a refusal of
the protocol or of a transition of the runtime. -/
def refusal? : Store.Error → Option Refusal
  | .refused e => some (.runtime e)
  | .writeRefused "protocol_policy" => some .policy
  | _ => none

section Programs

variable {m : Type → Type} [Monad m] [MonadExcept Store.Error m]

/-! ### Loading -/

/-- Takes the protocol lock: writing moves run one at a time. -/
def lockWith (q : ProtocolSqlSession m) : m Unit := do
  let row ← q.lockProtocol {}
  if row.isSome then pure () else throw (.corrupt "protocol_lock" "id" "missing")

/-- The rows of the protocol tables, read through the selects and decoded. -/
def loadRowsWith (q : ProtocolSqlSession m) (codec : OutcomeCodec O) : m (Rows O) := do
  let offers ← q.selectProtocolOffers {}
  let offers ← MonadExcept.ofExcept (offers.toList.mapM offerOfRow)
  let releases ← q.selectProtocolReleases {}
  let releases ← MonadExcept.ofExcept (releases.toList.mapM releaseOfRow)
  let studies ← q.selectProtocolStudies {}
  let studies ← MonadExcept.ofExcept (studies.toList.mapM metaOfRow)
  let allocations ← q.selectProtocolAllocations {}
  let allocations ← MonadExcept.ofExcept (allocations.toList.mapM allocationOfRow)
  let commitments ← q.selectProtocolCommitments {}
  let commitments ← MonadExcept.ofExcept (commitments.toList.mapM commitmentOfRow)
  let deliveries ← q.selectProtocolDeliveries {}
  let deliveries ← MonadExcept.ofExcept (deliveries.toList.mapM (deliveryOfRow codec))
  pure ⟨offers, releases, studies, allocations, commitments, deliveries⟩

/-- The protocol tables of the loaded rows; `corrupt` when an offer is not
stored under its position. -/
def loadTablesWith (q : ProtocolSqlSession m) (codec : OutcomeCodec O) : m (Tables O) := do
  let rows ← loadRowsWith q codec
  if rows.tables.indexed then pure rows.tables
  else throw (.corrupt "protocol_offers" "source_idx" "not dense")

/-- The study a move names. -/
def studyOf : Move O → Option StudyId
  | .actor (.requestEnrollment id _ _ _) | .actor (.pause id) | .actor (.continueStudy id)
  | .actor (.submitVerdicts id _) | .actor (.inspect id)
  | .trusted (.finalizeOutcome id _ _ _) | .trusted (.settlePrefix id) => some id
  | .actor (.register _) | .trusted (.offer _ _) | .trusted (.release _) => none

/-- Loads the study under its row lock; refuses an identity that is not the
stored spelling, which names no study of the store. -/
def loadCanonicalWith (q : SqlSession m) (id : StudyId) (readOnly : Bool) : m Store := do
  let loaded ← loadLockedWith q id readOnly
  if loaded.1 = id then pure loaded.2 else throw refusedPolicy

/-- The rows of the store a move plans on: the study it names, under its row
lock, or none. -/
def loadForWith (q : SqlSession m) (move : Move O) : m Store :=
  match studyOf move with
  | some id => loadCanonicalWith q id false
  | none => pure (Store.initial [])

/-- The rows of the store the reply of a move reads after its operation: the
study after an evaluation, otherwise those it planned on. -/
def loadAfterWith (q : SqlSession m) (move : Move O) (st : Store) : m Store :=
  match move with
  | .actor (.submitVerdicts id _) => loadCanonicalWith q id true
  | _ => pure st

/-! ### Running a plan -/

variable [TicketSource m]

/-- `Savi.Protocol.plan` on a store and a journal, its operations those of
the runtime on a session. -/
def planOn (sql : ProtocolSqlBackend m) (A : Authority O) (st : Store) (j : Journal O) :
    Move O → Plan O (SessionRuntime sql.toSqlBackend A.host)
  | .actor a => actorPlan st j a
  | .trusted t => trustedPlan A st j t

/-- Admits a unit of a study on a session; fails on an exclusion, which the
authority rules out. -/
def settleWith (sql : ProtocolSqlBackend m) (A : Authority O) (s : sql.Session) (id : StudyId)
    (e : Enrollment) : m Unit := do
  match ← (Runtime.admit id e.unit : SessionRuntime sql.toSqlBackend A.host _) s with
  | none => pure ()
  | some rule => throw (.refused (.unregisteredRule rule))

/-- Runs a plan on a session and returns its reply and journal: a refused
plan fails, an operation runs on the session and the reply reads the store
`after` loads, a drain admits each unit in order. -/
def executeWith (sql : ProtocolSqlBackend m) (A : Authority O) (s : sql.Session)
    (after : m Store) (j : Journal O) :
    Plan O (SessionRuntime sql.toSqlBackend A.host) → m (Reply × Journal O)
  | .refused => throw refusedPolicy
  | .localUpdate j' => pure (.done, j')
  | .call op finish => do
    let x ← op s
    let st ← after
    pure (finish x st)
  | .drain id es => do
    es.forM (settleWith sql A s id)
    pure (.done, j)

/-! ### Writing the journal -/

omit [TicketSource m]

/-- Appends an offer under the next source index. -/
def writeOfferWith (q : ProtocolSqlSession m) (t : Tables O) (x : Offer) : m Unit := do
  let p ← MonadExcept.ofExcept (offerParams (nextKey (t.offers.map (·.1))) x)
  let _ ← q.insertProtocolOffer p
  pure ()

/-- Appends a release under the next position. -/
def writeReleaseWith (q : ProtocolSqlSession m) (t : Tables O) (unit : UnitId) : m Unit := do
  let p ← MonadExcept.ofExcept (releaseParams (nextKey (t.releases.map (·.1))) unit)
  let _ ← q.insertProtocolRelease p
  pure ()

/-- Appends a commitment of a study under the next position. -/
def writeCommitmentWith (q : ProtocolSqlSession m) (t : Tables O) (id : StudyId)
    (c : Commitment) (ordinal : Nat) : m Unit := do
  let p ← MonadExcept.ofExcept
    (commitmentParams (nextKey (t.commitments.map (·.1))) id c ordinal)
  let _ ← q.insertProtocolCommitment p
  pure ()

/-- Writes `Journal.register`: the row of the study at the next source index
and its registration commitment. -/
def writeRegistrationWith (q : ProtocolSqlSession m) (t : Tables O) (id : StudyId) : m Unit := do
  let p ← MonadExcept.ofExcept (metaParams id t.offers.length false)
  let _ ← q.insertProtocolStudy p
  writeCommitmentWith q t id (.registration t.offers.length) 0

/-- Writes `Journal.allocate`: the allocation of the study under its next
ordinal and its allocation commitment. -/
def writeAllocationWith (q : ProtocolSqlSession m) (t : Tables O) (id : StudyId)
    (a : AllocationRecord) : m Unit := do
  let ordinal := nextKey ((t.allocations id).map (·.1))
  let p ← MonadExcept.ofExcept (allocationParams id ordinal a)
  let _ ← q.insertProtocolAllocation p
  writeCommitmentWith q t id (.allocation a) ordinal

/-- Sets the pause flag of a study, which must change one row. -/
def writePausedWith (q : ProtocolSqlSession m) (id : StudyId) (paused : Bool) : m Unit := do
  let result ← q.updateProtocolPaused { studyId := id.value, paused }
  if result.tag == "UPDATE 1" then pure () else throw (.writeRefused "update_protocol_paused")

/-- Appends a delivery under the next position. -/
def writeDeliveryWith (q : ProtocolSqlSession m) (codec : OutcomeCodec O) (t : Tables O)
    (d : Delivery O) : m Unit := do
  let p ← MonadExcept.ofExcept (deliveryParams codec (nextKey (t.deliveries.map (·.1))) d)
  let _ ← q.insertProtocolDelivery p
  pure ()

/-- Writes what a move's plan changed of the journal the tables hold, given
the reply and the journal the plan returned: an offer, a first release, a
registration, the allocation of an enrollment, a pause flag, a first
delivery, or nothing. -/
def persistWith (q : ProtocolSqlSession m) (codec : OutcomeCodec O) (t : Tables O) :
    Move O → Reply → Journal O → m Unit
  | .trusted (.offer unit data), _, _ => writeOfferWith q t ⟨unit, data⟩
  | .trusted (.release unit), _, _ =>
    if unit ∈ t.journal.released then pure () else writeReleaseWith q t unit
  | .actor (.register _), .registered id, _ => writeRegistrationWith q t id
  | .actor (.requestEnrollment id _ _ _), _, j' =>
    match (j'.meta id).bind (·.allocations.getLast?) with
    | some a => writeAllocationWith q t id a
    | none => throw (.corrupt "protocol_allocations" "ordinal" "no allocation")
  | .actor (.pause id), _, _ => writePausedWith q id true
  | .actor (.continueStudy id), _, _ => writePausedWith q id false
  | .trusted (.finalizeOutcome id unit arm outcome), _, _ =>
    if (t.journal.deliveredOutcomes id unit arm).isSome then pure ()
    else writeDeliveryWith q codec t ⟨⟨unit, arm, outcome⟩, id⟩
  | _, _, _ => pure ()

/-! ### Moves -/

variable [TicketSource m]

/-- The body of `inspect` on a session: loads the study and returns the
status its plan replies with. -/
def inspectWith (sql : ProtocolSqlBackend m) (A : Authority O) (id : StudyId) (s : sql.Session) :
    m Reply := do
  let st ← loadCanonicalWith (sql.ops s).toSqlSession id true
  let r ← executeWith sql A s (pure st) {} (planOn sql A st {} (.actor (.inspect id)))
  pure r.1

/-- The body of a writing move on a session: takes the protocol lock, loads
the journal and the study the move names under its row lock, runs the plan
of `Savi.Protocol.plan` and writes the journal rows of what the plan changed. -/
def writeMoveWith (sql : ProtocolSqlBackend m) (A : Authority O) (codec : OutcomeCodec O)
    (move : Move O) (s : sql.Session) : m Reply := do
  lockWith (sql.ops s)
  let t ← loadTablesWith (sql.ops s) codec
  let st ← loadForWith (sql.ops s).toSqlSession move
  let r ← executeWith sql A s (loadAfterWith (sql.ops s).toSqlSession move st) t.journal
    (planOn sql A st t.journal move)
  persistWith (sql.ops s) codec t move r.1 r.2
  pure r.1

/-- One move as one transaction: `inspect` on a read-only snapshot, every
other move in a writing transaction, so the rows of the store and of the
journal commit together. A plan the protocol refuses, a transition the
runtime refuses and a failed query each fail the body, which rolls both
back. -/
def runMoveWith (sql : ProtocolSqlBackend m) (A : Authority O) (codec : OutcomeCodec O) :
    Move O → m Reply
  | .actor (.inspect id) => sql.transact true (inspectWith sql A id)
  | move => sql.transact false (writeMoveWith sql A codec move)

end Programs

end Savi.ProtocolStore
