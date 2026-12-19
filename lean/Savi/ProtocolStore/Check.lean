import Savi.ProtocolStore.Postgres

/-!
# The run-checkable predicates on a persisted journal

Twelve predicates on the rows of the protocol tables evaluated two ways: on
the loaded rows, which is the definition, and through the shipped queries
under `sql/queries`, one per predicate, each returning the violating rows
and so empty exactly when its predicate holds.
-/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

/-- What the predicates read: the decoded rows of the protocol tables, the
enrollments of the registered studies in the order of
`select_protocol_enrollments.sql`, and the identities of the stored studies. -/
structure Audit (O : Type) extends Rows O where
  /-- The study, the ordinal and the unit of each enrollment of a registered
  study. -/
  enrollments : List (StudyId × Nat × UnitId)
  /-- The identities of the studies of the runtime. -/
  stored : List StudyId

/-- The keys are `0, 1, ...` in row order. -/
def denseKeys (keys : List Nat) : Bool := keys == List.range keys.length

namespace Audit

variable {O : Type}

/-- The source indices of the offers are dense from 0. Evaluated by
`sql/queries/check_protocol_offers_dense.sql`. -/
def offersDense (a : Audit O) : Bool := denseKeys (a.offers.map (·.1))

/-- The positions of the releases are dense from 0. Evaluated by
`sql/queries/check_protocol_releases_dense.sql`. -/
def releasesDense (a : Audit O) : Bool := denseKeys (a.releases.map (·.1))

/-- The positions of the commitments are dense from 0. Evaluated by
`sql/queries/check_protocol_commitments_dense.sql`. -/
def commitmentsDense (a : Audit O) : Bool := denseKeys (a.commitments.map (·.1))

/-- The positions of the deliveries are dense from 0. Evaluated by
`sql/queries/check_protocol_deliveries_dense.sql`. -/
def deliveriesDense (a : Audit O) : Bool := denseKeys (a.deliveries.map (·.1))

/-- The allocations of a study, in the order of their ordinals. -/
def allocationsOf (a : Audit O) (id : StudyId) : List (Nat × AllocationRecord) :=
  (a.allocations.filter fun x => x.1 == id).map (·.2)

/-- The commitments of a study, in the order of their positions. -/
def commitmentsOf (a : Audit O) (id : StudyId) : List Commitment :=
  (a.commitments.filter fun x => x.2.1 == id).map (·.2.2)

/-- The ordinals of the allocations of each study are dense from 0.
Evaluated by `sql/queries/check_protocol_allocations_dense.sql`. -/
def allocationsDense (a : Audit O) : Bool :=
  a.allocations.all fun x => denseKeys ((a.allocationsOf x.1).map (·.1))

/-- Every allocation names the offer of its unit, at or after the source
cursor of its study and after the allocations before it. Evaluated by
`sql/queries/check_protocol_allocations_offered.sql`. -/
def allocationsOffered (a : Audit O) : Bool :=
  a.allocations.all fun x =>
    (a.offers.all fun o => o.1 != x.2.2.sourceIdx || o.2.unit == x.2.2.offer.unit) &&
      (a.studies.all fun s => s.1 != x.1 || Decidable.decide (s.2.1 ≤ x.2.2.sourceIdx)) &&
      Decidable.decide (((a.allocationsOf x.1).map (·.2.sourceIdx)).Pairwise (· < ·))

/-- The allocations of the registered studies are their enrollments: the
same units under the same ordinals. Evaluated by
`sql/queries/check_protocol_allocations_enrolled.sql`. -/
def allocationsEnrolled (a : Audit O) : Bool :=
  a.allocations.map (fun x => (x.1, x.2.1, x.2.2.offer.unit)) == a.enrollments

/-- The commitments of a registered study are its registration at its
source cursor and then its allocations in the order of their ordinals.
Evaluated by `sql/queries/check_protocol_commitments_indexed.sql`. -/
def commitmentsIndexed (a : Audit O) : Bool :=
  a.studies.all fun s =>
    (a.commitmentsOf s.1).zipIdx.all fun
      | (c, 0) => c == .registration s.2.1
      | (c, k + 1) => a.allocations.any fun x =>
          x.1 == s.1 && x.2.1 == k && c == .allocation x.2.2

/-- A registered study has one commitment more than allocations. Evaluated
by `sql/queries/check_protocol_studies_indexed.sql`. -/
def studiesIndexed (a : Audit O) : Bool :=
  a.studies.all fun s =>
    (a.commitmentsOf s.1).length == 1 + (a.allocationsOf s.1).length

/-- Every study of the runtime is registered with the protocol. Evaluated by
`sql/queries/check_protocol_studies_registered.sql`. -/
def studiesRegistered (a : Audit O) : Bool :=
  a.stored.all fun id => a.studies.any fun s => s.1 == id

/-- Every delivery is of a released unit. Evaluated by
`sql/queries/check_protocol_deliveries_released.sql`. -/
def deliveriesReleased (a : Audit O) : Bool :=
  a.deliveries.all fun d => a.releases.any fun r => r.2 == d.2.unit

/-- Every delivery is of a unit enrolled in its registered study. Evaluated
by `sql/queries/check_protocol_deliveries_enrolled.sql`. -/
def deliveriesEnrolled (a : Audit O) : Bool :=
  a.deliveries.all fun d => a.enrollments.any fun e => e.1 == d.2.study && e.2.2 == d.2.unit

end Audit

/-- The twelve predicates of a journal, each as evaluated. -/
structure ProtocolReport where
  /-- `Audit.offersDense`. -/
  offersDense : Bool
  /-- `Audit.releasesDense`. -/
  releasesDense : Bool
  /-- `Audit.commitmentsDense`. -/
  commitmentsDense : Bool
  /-- `Audit.deliveriesDense`. -/
  deliveriesDense : Bool
  /-- `Audit.allocationsDense`. -/
  allocationsDense : Bool
  /-- `Audit.allocationsOffered`. -/
  allocationsOffered : Bool
  /-- `Audit.allocationsEnrolled`. -/
  allocationsEnrolled : Bool
  /-- `Audit.commitmentsIndexed`. -/
  commitmentsIndexed : Bool
  /-- `Audit.studiesIndexed`. -/
  studiesIndexed : Bool
  /-- `Audit.studiesRegistered`. -/
  studiesRegistered : Bool
  /-- `Audit.deliveriesReleased`. -/
  deliveriesReleased : Bool
  /-- `Audit.deliveriesEnrolled`. -/
  deliveriesEnrolled : Bool
deriving DecidableEq, Repr

/-- Whether every predicate holds. -/
def ProtocolReport.all (r : ProtocolReport) : Bool :=
  r.offersDense && r.releasesDense && r.commitmentsDense && r.deliveriesDense &&
    r.allocationsDense && r.allocationsOffered && r.allocationsEnrolled &&
    r.commitmentsIndexed && r.studiesIndexed && r.studiesRegistered && r.deliveriesReleased &&
    r.deliveriesEnrolled

/-- The report of loaded rows: the predicates of `Audit`. -/
def ProtocolReport.ofAudit {O : Type} (a : Audit O) : ProtocolReport :=
  { offersDense := a.offersDense
    releasesDense := a.releasesDense
    commitmentsDense := a.commitmentsDense
    deliveriesDense := a.deliveriesDense
    allocationsDense := a.allocationsDense
    allocationsOffered := a.allocationsOffered
    allocationsEnrolled := a.allocationsEnrolled
    commitmentsIndexed := a.commitmentsIndexed
    studiesIndexed := a.studiesIndexed
    studiesRegistered := a.studiesRegistered
    deliveriesReleased := a.deliveriesReleased
    deliveriesEnrolled := a.deliveriesEnrolled }

namespace PostgresProtocol

variable {O : Type}

/-- The rows the predicates read, loaded on a session. -/
def loadAudit (conn : Session) (codec : OutcomeCodec O) : DbM (Audit O) := do
  let rows ← loadRowsWith (session conn) codec
  let enrollments ← DbM.query (SelectProtocolEnrollments.run conn {})
  let enrollments ← DbM.ofExcept (enrollments.toList.mapM fun r => do
    let ordinal ← natOf "enrollments" "ordinal" r.val.ordinal
    pure ((⟨r.val.studyId⟩ : StudyId), ordinal, (⟨r.val.unitId⟩ : UnitId)))
  let stored ← DbM.query (SelectStudyIds.run conn {})
  pure { rows with enrollments, stored := stored.toList.map fun r => ⟨r.val.id⟩ }

/-- Loads the rows in a read-only snapshot and evaluates the predicates on
them. -/
def checkProtocol (conn : Conn) (codec : OutcomeCodec O) : DbM ProtocolReport :=
  transaction conn true fun session => do
    pure (ProtocolReport.ofAudit (← loadAudit session codec))

/-- Evaluates the shipped queries in a read-only snapshot: a predicate holds
when its query returns no row. -/
def checkProtocolSql (conn : Conn) : DbM ProtocolReport :=
  transaction conn true fun session => do
    let offersDense := (← DbM.query (CheckProtocolOffersDense.run session {})).isEmpty
    let releasesDense := (← DbM.query (CheckProtocolReleasesDense.run session {})).isEmpty
    let commitmentsDense := (← DbM.query (CheckProtocolCommitmentsDense.run session {})).isEmpty
    let deliveriesDense := (← DbM.query (CheckProtocolDeliveriesDense.run session {})).isEmpty
    let allocationsDense := (← DbM.query (CheckProtocolAllocationsDense.run session {})).isEmpty
    let allocationsOffered :=
      (← DbM.query (CheckProtocolAllocationsOffered.run session {})).isEmpty
    let allocationsEnrolled :=
      (← DbM.query (CheckProtocolAllocationsEnrolled.run session {})).isEmpty
    let commitmentsIndexed :=
      (← DbM.query (CheckProtocolCommitmentsIndexed.run session {})).isEmpty
    let studiesIndexed := (← DbM.query (CheckProtocolStudiesIndexed.run session {})).isEmpty
    let studiesRegistered :=
      (← DbM.query (CheckProtocolStudiesRegistered.run session {})).isEmpty
    let deliveriesReleased :=
      (← DbM.query (CheckProtocolDeliveriesReleased.run session {})).isEmpty
    let deliveriesEnrolled :=
      (← DbM.query (CheckProtocolDeliveriesEnrolled.run session {})).isEmpty
    pure (ProtocolReport.mk offersDense releasesDense commitmentsDense deliveriesDense
      allocationsDense allocationsOffered allocationsEnrolled commitmentsIndexed studiesIndexed
      studiesRegistered deliveriesReleased deliveriesEnrolled)

end PostgresProtocol

end Savi.ProtocolStore
