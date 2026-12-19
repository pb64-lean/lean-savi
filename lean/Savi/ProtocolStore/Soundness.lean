import Savi.ProtocolStore.Ops
import Savi.ProtocolStore.RoundTrip

/-!
# Protocol moves over checked queries as protocol steps

The contract of a backend of the protocol's checked queries on a storage
backend, query by query, beside the contract of the runtime's queries
(`Savi.Store.SqlContract`): what each select reads from the protocol tables
in the order of its `ORDER BY`, what each insert and update does to them, an
insert into a relation read back in an order appending its row when the
row's key lies beyond the keys stored, and the entropy a draw consumes.
Under the contract a move of `runMoveWith` that commits is a step of
`Savi.Protocol.ProtocolStep` on the store and the journal the backend holds,
and a move that refuses or fails leaves both as they are
(`ProtocolSqlContract.runMove_sound`).
-/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

/-- The entropy a state draws from: the raw tape of tickets and the number
of tickets drawn from it. -/
structure Entropy where
  /-- The tickets of successive draws. -/
  raw : Nat → Ticket
  /-- The number of tickets drawn. -/
  drawn : Nat

variable {O : Type} {m : Type → Type} [Monad m] [MonadExcept Store.Error m] [TicketSource m]

/-- The contract of a backend of the protocol's checked queries on a storage
backend whose states hold the protocol tables `tables` and the entropy
`entropy`, beside the contract of the runtime's queries on it. -/
structure ProtocolSqlContract (B : Storage m Store.Error) (sql : ProtocolSqlBackend m)
    (codec : OutcomeCodec O) (tables : B.State → Tables O) (entropy : B.State → Entropy) : Prop
    extends SqlContract B sql.toSqlBackend where
  /-- `pure` leaves the tables and the entropy as they are. -/
  pureKeeps : ∀ {α : Type} (a : α) d r d', B.Runs (pure a : m α) d r d' →
    tables d' = tables d ∧ entropy d' = entropy d
  /-- A draw leaves the tables as they are and returns the next ticket of the
  raw tape. -/
  drawKeeps : ∀ d r d', B.Runs (TicketSource.draw : m Ticket) d r d' →
    tables d' = tables d ∧ ∀ t, r = .ok t →
      t = (entropy d).raw (entropy d).drawn ∧ (entropy d').drawn = (entropy d).drawn + 1
  /-- No run changes the raw tape. -/
  rawFixed : ∀ {α : Type} (x : m α) d r d', B.Runs x d r d' → (entropy d').raw = (entropy d).raw
  /-- A read-only transaction leaves the tables as they are. The entropy it leaves is not
  stated. -/
  snapshotKeeps : ∀ {α : Type} (body : sql.Session → m α) d r d',
    B.Runs (sql.transact true body) d r d' → tables d' = tables d
  /-- A writing transaction rolls the store and the tables back together and
  does not return, or commits one run of its body, returning only what that
  run returns. The entropy a rollback leaves is not stated: whether the
  tickets its body drew stay drawn is a property of the backend. -/
  commitKeeps : ∀ {α : Type} (body : sql.Session → m α) d r d',
    B.Runs (sql.transact false body) d r d' →
      (B.view d' = B.view d ∧ tables d' = tables d ∧ ∀ a, r ≠ .ok a) ∨
        ∃ s a, B.Runs (body s) d (.ok a) d' ∧ ∀ b, r = .ok b → b = a
  /-- A query of the runtime leaves the tables and the entropy as they are. -/
  runtimeKeeps : ∀ s {α : Type} (x : m α), (sql.ops s).toSqlSession.Query x →
    ∀ d a d', B.Runs x d (.ok a) d' → tables d' = tables d ∧ entropy d' = entropy d
  /-- `lock_protocol.sql` changes nothing. -/
  lockProtocol : ∀ s p d row d', B.Runs ((sql.ops s).lockProtocol p) d (.ok row) d' →
    B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d
  /-- `select_protocol_offers.sql` returns the offers in the order of their
  source indices. -/
  selectProtocolOffers : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolOffers p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM offerOfRow = .ok xs → xs = (tables d).offers
  /-- `select_protocol_releases.sql` returns the releases in the order of
  their positions. -/
  selectProtocolReleases : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolReleases p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM releaseOfRow = .ok xs → xs = (tables d).releases
  /-- `select_protocol_studies.sql` returns the row of each study. -/
  selectProtocolStudies : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolStudies p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM metaOfRow = .ok xs →
          ∀ id, (xs.find? fun r => Decidable.decide (r.1 = id)).map (·.2) = (tables d).studies id
  /-- `select_protocol_allocations.sql` returns the allocations of each study
  in the order of their ordinals. -/
  selectProtocolAllocations : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolAllocations p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM allocationOfRow = .ok xs →
          ∀ id, (xs.filter fun r => Decidable.decide (r.1 = id)).map (·.2) =
            (tables d).allocations id
  /-- `select_protocol_commitments.sql` returns the commitments in the order
  of their positions. -/
  selectProtocolCommitments : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolCommitments p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM commitmentOfRow = .ok xs → xs = (tables d).commitments
  /-- `select_protocol_deliveries.sql` returns the deliveries in the order of
  their positions. -/
  selectProtocolDeliveries : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectProtocolDeliveries p) d (.ok rows) d' →
      B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d ∧
        ∀ xs, rows.toList.mapM (deliveryOfRow codec) = .ok xs → xs = (tables d).deliveries
  /-- `insert_protocol_offer.sql` appends the offer when its source index is
  greater than those stored: `ORDER BY source_idx` reads it back last. -/
  insertProtocolOffer : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolOffer p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolOffers.Row) x, row.val = ⟨p.sourceIdx, p.unitId, p.data⟩ →
          offerOfRow row = .ok x → (∀ y ∈ (tables d).offers, y.1 < x.1) →
            tables d' = { tables d with offers := (tables d).offers ++ [x] }
  /-- `insert_protocol_release.sql` appends the release when its position is
  greater than those stored: `ORDER BY seq` reads it back last. -/
  insertProtocolRelease : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolRelease p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolReleases.Row) x, row.val = ⟨p.seq, p.unitId⟩ →
          releaseOfRow row = .ok x → (∀ y ∈ (tables d).releases, y.1 < x.1) →
            tables d' = { tables d with releases := (tables d).releases ++ [x] }
  /-- `insert_protocol_study.sql` stores the row of a study that has none, and
  so no allocation: the foreign key of `savi.protocol_allocations`. -/
  insertProtocolStudy : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolStudy p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolStudies.Row) x, row.val = ⟨p.studyId, p.sourceStart, p.paused⟩ →
          metaOfRow row = .ok x →
            (tables d).studies (B.key x.1) = none ∧ (tables d).allocations (B.key x.1) = [] ∧
              tables d' = { tables d with
                studies := fun i => if i = B.key x.1 then some x.2 else (tables d).studies i }
  /-- `update_protocol_paused.sql` reporting one row sets the pause flag of
  the study. -/
  updateProtocolPaused : ∀ s p d c d',
    B.Runs ((sql.ops s).updateProtocolPaused p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        (c.tag = "UPDATE 1" → ∀ x, (tables d).studies (B.key ⟨p.studyId⟩) = some x →
          tables d' = { tables d with
            studies := fun i =>
              if i = B.key ⟨p.studyId⟩ then some (x.1, p.paused) else (tables d).studies i })
  /-- `insert_protocol_allocation.sql` appends the allocation of a stored
  offer to those of its study when its ordinal is greater than theirs:
  `ORDER BY study_id, ordinal` reads it back last of the study. -/
  insertProtocolAllocation : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolAllocation p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolAllocations.Row) x,
          row.val = ⟨p.studyId, p.ordinal, p.unitId, p.sourceIdx, p.allocationPrefix,
            p.deliveryCount, row.val.data⟩ →
          allocationOfRow row = .ok x → (x.2.2.sourceIdx, x.2.2.offer) ∈ (tables d).offers →
          (∀ y ∈ (tables d).allocations (B.key x.1), y.1 < x.2.1) →
            tables d' = { tables d with
              allocations := fun i =>
                if i = B.key x.1 then (tables d).allocations i ++ [x.2]
                else (tables d).allocations i }
  /-- `insert_protocol_commitment.sql` appends the commitment, an allocation
  the one stored for its study at the ordinal it names, when its position is
  greater than those stored: `ORDER BY seq` reads it back last. -/
  insertProtocolCommitment : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolCommitment p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolCommitments.Row) x,
          row.val.seq = some p.seq → row.val.studyId = some p.studyId →
          row.val.kind = some p.kind → row.val.sourceStart = p.sourceStart →
          row.val.allocationOrdinal = p.allocationOrdinal →
          commitmentOfRow row = .ok x →
          (∀ a, x.2.2 = .allocation a → ∃ i k, p.allocationOrdinal = some i ∧
            Codec.natOfInt64? i = some k ∧ (k, a) ∈ (tables d).allocations (B.key x.2.1)) →
          (∀ y ∈ (tables d).commitments, y.1 < x.1) →
            tables d' = { tables d with
              commitments := (tables d).commitments ++ [(x.1, B.key x.2.1, x.2.2)] }
  /-- `insert_protocol_delivery.sql` appends the delivery when its position
  is greater than those stored: `ORDER BY seq` reads it back last. -/
  insertProtocolDelivery : ∀ s p d c d',
    B.Runs ((sql.ops s).insertProtocolDelivery p) d (.ok c) d' →
      B.view d' = B.view d ∧ entropy d' = entropy d ∧
        ∀ (row : SelectProtocolDeliveries.Row) x,
          row.val = ⟨p.seq, p.studyId, p.unitId, p.arm, p.outcome⟩ →
          deliveryOfRow codec row = .ok x → (∀ y ∈ (tables d).deliveries, y.1 < x.1) →
            tables d' = { tables d with
              deliveries := (tables d).deliveries ++
                [(x.1, { x.2 with study := B.key x.2.study })] }

/-- The protocol state a state of the backend holds: its store, as a state
of the runtime on a session (`Savi.Store.sessionStorage`), and the journal
of its protocol tables. -/
def stateOf (B : Storage m Store.Error) (sql : ProtocolSqlBackend m) (A : Authority O)
    (tables : B.State → Tables O) (d : B.State) :
    ProtocolState O (sessionStorage B sql.toSqlBackend A.host) :=
  ⟨⟨B.view d, d, rfl⟩, (tables d).journal⟩

/-- The state of the runtime on a session a state of the backend holds. -/
private def sessionOf (B : Storage m Store.Error) (sql : ProtocolSqlBackend m) (A : Authority O)
    (d : B.State) : (sessionStorage B sql.toSqlBackend A.host).State :=
  ⟨B.view d, d, rfl⟩

omit [Monad m] [MonadExcept Store.Error m] [TicketSource m] in
private theorem sessionOf_eq {B : Storage m Store.Error} {sql : ProtocolSqlBackend m}
    {A : Authority O} {d d' : B.State} (h : B.view d' = B.view d) :
    sessionOf B sql A d' = sessionOf B sql A d :=
  Subtype.ext h

omit [Monad m] [MonadExcept Store.Error m] [TicketSource m] in
private theorem stateOf_eq {B : Storage m Store.Error} {sql : ProtocolSqlBackend m}
    {A : Authority O} {tables : B.State → Tables O} {d d' : B.State}
    (hv : B.view d' = B.view d) (ht : tables d' = tables d) :
    stateOf B sql A tables d' = stateOf B sql A tables d := by
  show (⟨sessionOf B sql A d', (tables d').journal⟩ : ProtocolState O _) =
    ⟨sessionOf B sql A d, (tables d).journal⟩
  rw [sessionOf_eq hv, ht]

/-! ### Tables -/

private theorem Tables.eq_of {t u : Tables O} (h₁ : t.offers = u.offers)
    (h₂ : t.releases = u.releases) (h₃ : ∀ id, t.studies id = u.studies id)
    (h₄ : ∀ id, t.allocations id = u.allocations id) (h₅ : t.commitments = u.commitments)
    (h₆ : t.deliveries = u.deliveries) : t = u := by
  cases t
  cases u
  simp only [Tables.mk.injEq]
  exact ⟨h₁, h₂, funext h₃, funext h₄, h₅, h₆⟩

private theorem lt_nextKey {keys : List Nat} {k : Nat} (h : k ∈ keys) : k < nextKey keys := by
  have step : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl (fun n k => max n (k + 1)) n ∧
      ∀ k ∈ l, k < l.foldl (fun n k => max n (k + 1)) n := by
    intro l
    induction l with
    | nil => exact fun n => ⟨Nat.le_refl n, fun _ hk => nomatch hk⟩
    | cons a l ih =>
      intro n
      obtain ⟨hle, hlt⟩ := ih (max n (a + 1))
      refine ⟨Nat.le_trans (Nat.le_max_left ..) hle, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)) hle
      · exact hlt k hk
  exact (step keys 0).2 k h

private theorem lt_nextKey_map {α : Type} {l : List (Nat × α)} {y : Nat × α} (h : y ∈ l) :
    y.1 < nextKey (l.map (·.1)) :=
  lt_nextKey (List.mem_map_of_mem h)

/-- An offer of the journal of tables that store each offer under its position
is stored under its position. -/
private theorem mem_offers_of_indexed {t : Tables O} (h : t.indexed = true) {idx : Nat}
    {x : Offer} (hx : t.journal.offers[idx]? = some x) : (idx, x) ∈ t.offers := by
  have hkeys : t.offers.map (·.1) = List.range t.offers.length := of_decide_eq_true h
  have hx' : (t.offers.map (·.2))[idx]? = some x := hx
  rw [List.getElem?_map] at hx'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx'
  have hlt : idx < t.offers.length := (List.getElem?_eq_some_iff.mp hy).1
  have hk : (t.offers.map (·.1))[idx]? = some y.1 := by rw [List.getElem?_map, hy]; rfl
  rw [hkeys, List.getElem?_range hlt] at hk
  have : y = (idx, y.2) := by rw [Option.some.inj hk]
  rw [← this]
  exact List.mem_of_getElem? hy

private theorem journal_eq {j k : Journal O} (h₁ : j.offers = k.offers)
    (h₂ : j.commitments = k.commitments) (h₃ : ∀ id, j.meta id = k.meta id)
    (h₄ : j.released = k.released) (h₅ : j.deliveries = k.deliveries) : j = k := by
  cases j
  cases k
  simp only [Journal.mk.injEq]
  exact ⟨h₁, h₂, funext h₃, h₄, h₅⟩

/-! ### Plans on a load -/

/-- A move that names no study plans without the store. -/
private theorem planOn_none (sql : ProtocolSqlBackend m) (A : Authority O) {move : Move O}
    (h : studyOf move = none) (st st' : Store) (j : Journal O) :
    planOn sql A st j move = planOn sql A st' j move := by
  cases move with
  | actor a => cases a <;> first | rfl | cases h
  | trusted t => cases t <;> first | rfl | cases h

/-- The plan of a move on a load of the study it names is its plan on the
store. -/
private theorem planOn_loaded (sql : ProtocolSqlBackend m) (A : Authority O) {move : Move O}
    {view st : Store} {x : Study} (hview : view.Invariant) (hl : view.LoadsStudy x st)
    (hmove : studyOf move = some x.id) (j : Journal O) :
    planOn sql A st j move = planOn sql A view j move := by
  obtain ⟨hst, henr, hadm, hev, hinv⟩ := hl.reads
  obtain ⟨hexc, hin, hinputs⟩ := hinv hview
  have hstudy : view.study x.id = some x := hl.1
  have henrollment : ∀ unit, st.enrollment x.id unit = view.enrollment x.id unit := fun unit => by
    unfold Store.enrollment
    rw [henr]
  have haccepts : ∀ e arm, accepts st x e arm = accepts view x e arm := fun e arm => by
    unfold accepts
    rw [hexc]
  have hready : readyPrefix st x = readyPrefix view x := by
    unfold readyPrefix pendingCommitted committedEnrollments available Store.admitted
    simp only [henr, hadm, hexc, hin]
  have hlatest : st.latestEvaluation x.id = view.latestEvaluation x.id := by
    unfold Store.latestEvaluation
    rw [hev]
  cases move with
  | actor a =>
    cases a with
    | register spec => cases hmove
    | requestEnrollment id unit idx data =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, actorPlan, hst, hstudy]
      cases j.meta x.id with
      | none => rfl
      | some info => simp only [hinputs]
    | pause id =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, actorPlan, pausePlan, hst, hstudy]
    | continueStudy id =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, actorPlan, pausePlan, hst, hstudy]
    | submitVerdicts id vs =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, actorPlan, hst, hstudy]
    | inspect id =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, actorPlan, hst, hstudy, hlatest]
  | trusted t =>
    cases t with
    | offer u data => cases hmove
    | release u => cases hmove
    | finalizeOutcome id u a o =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, trustedPlan, finalizePlan, hst, hstudy, henrollment]
      cases view.enrollment x.id u with
      | none => rfl
      | some e => simp only [haccepts]
    | settlePrefix id =>
      obtain rfl : id = x.id := Option.some.inj hmove
      simp only [planOn, trustedPlan, hst, hstudy, hready]

namespace ProtocolSqlContract

variable {B : Storage m Store.Error} {sql : ProtocolSqlBackend m} {codec : OutcomeCodec O}
  {tables : B.State → Tables O} {entropy : B.State → Entropy} {A : Authority O}

/-- The second state holds the store, the tables and the entropy of the first. -/
private def Same (_ : ProtocolSqlContract B sql codec tables entropy) (d d' : B.State) : Prop :=
  B.view d' = B.view d ∧ tables d' = tables d ∧ entropy d' = entropy d

section Runs

variable (C : ProtocolSqlContract B sql codec tables entropy)
include C

private theorem same_trans {d₁ d₂ d₃ : B.State} (h₁ : C.Same d₁ d₂) (h₂ : C.Same d₂ d₃) :
    C.Same d₁ d₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

private theorem bind_ok {α β : Type} {x : m α} {f : α → m β} {d d' : B.State} {b : β}
    (hrun : B.Runs (x >>= f) d (.ok b) d') :
    ∃ a d₁, B.Runs x d (.ok a) d₁ ∧ B.Runs (f a) d₁ (.ok b) d' := by
  rcases C.runBind x f d _ d' hrun with h₁ | ⟨e, -, he⟩
  · exact h₁
  · cases he

private theorem pure_ok {α : Type} {a b : α} {d d' : B.State}
    (hrun : B.Runs (pure a : m α) d (.ok b) d') : b = a ∧ C.Same d d' := by
  obtain ⟨hr, hv⟩ := C.runPure a d _ d' hrun
  cases hr
  exact ⟨rfl, hv, C.pureKeeps a d _ d' hrun⟩

private theorem throw_ok {α : Type} {e : Store.Error} {a : α} {d d' : B.State}
    (hrun : B.Runs (throw e : m α) d (.ok a) d') : False :=
  C.runThrow e d _ d' hrun a rfl

private theorem ofExcept_ok {α : Type} {x : Except Store.Error α} {a : α} {d d' : B.State}
    (hrun : B.Runs (MonadExcept.ofExcept x : m α) d (.ok a) d') : x = .ok a ∧ C.Same d d' := by
  cases x with
  | ok b =>
    obtain ⟨rfl, hs⟩ := C.pure_ok hrun
    exact ⟨rfl, hs⟩
  | error e => exact (C.throw_ok hrun).elim

private theorem kept :
    Kept B sql.toSqlBackend fun d d' => tables d' = tables d ∧ entropy d' = entropy d :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ h₁ h₂ => ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩,
    fun a d d' hrun => C.pureKeeps a d _ d' hrun,
    fun s _ x hx d a d' hrun => C.runtimeKeeps s x hx d a d' hrun⟩

/-! ### Loads -/

private theorem lockWith_ok {s : sql.Session} {d d' : B.State} {u : Unit}
    (hrun : B.Runs (lockWith (sql.ops s)) d (.ok u) d') : C.Same d d' := by
  unfold lockWith at hrun
  obtain ⟨row, d₁, hq, hrun⟩ := C.bind_ok hrun
  have h₁ : C.Same d d₁ := C.lockProtocol s _ _ _ _ hq
  split at hrun
  · exact C.same_trans h₁ (C.pure_ok hrun).2
  · exact (C.throw_ok hrun).elim

private theorem loadRowsWith_ok {s : sql.Session} {d d' : B.State} {r : Rows O}
    (hrun : B.Runs (loadRowsWith (sql.ops s) codec) d (.ok r) d') :
    C.Same d d' ∧ r.tables = tables d := by
  unfold loadRowsWith at hrun
  obtain ⟨r₁, d₁, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₁⟩ := C.selectProtocolOffers s _ _ _ _ hq
  have hs : C.Same d d₁ := ⟨hv, ht, he⟩
  obtain ⟨offers, d₂, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₁, hs'⟩ := C.ofExcept_ok hx
  replace h₁ := h₁ _ hx₁
  replace hs := C.same_trans hs hs'
  obtain ⟨r₂, d₃, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₂⟩ := C.selectProtocolReleases s _ _ _ _ hq
  obtain ⟨releases, d₄, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₂, hs'⟩ := C.ofExcept_ok hx
  replace h₂ := h₂ _ hx₂
  rw [hs.2.1] at h₂
  replace hs := C.same_trans (C.same_trans hs ⟨hv, ht, he⟩) hs'
  obtain ⟨r₃, d₅, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₃⟩ := C.selectProtocolStudies s _ _ _ _ hq
  obtain ⟨studies, d₆, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₃, hs'⟩ := C.ofExcept_ok hx
  replace h₃ := h₃ _ hx₃
  rw [hs.2.1] at h₃
  replace hs := C.same_trans (C.same_trans hs ⟨hv, ht, he⟩) hs'
  obtain ⟨r₄, d₇, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₄⟩ := C.selectProtocolAllocations s _ _ _ _ hq
  obtain ⟨allocations, d₈, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₄, hs'⟩ := C.ofExcept_ok hx
  replace h₄ := h₄ _ hx₄
  rw [hs.2.1] at h₄
  replace hs := C.same_trans (C.same_trans hs ⟨hv, ht, he⟩) hs'
  obtain ⟨r₅, d₉, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₅⟩ := C.selectProtocolCommitments s _ _ _ _ hq
  obtain ⟨commitments, d₁₀, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₅, hs'⟩ := C.ofExcept_ok hx
  replace h₅ := h₅ _ hx₅
  rw [hs.2.1] at h₅
  replace hs := C.same_trans (C.same_trans hs ⟨hv, ht, he⟩) hs'
  obtain ⟨r₆, d₁₁, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, ht, he, h₆⟩ := C.selectProtocolDeliveries s _ _ _ _ hq
  obtain ⟨deliveries, d₁₂, hx, hrun⟩ := C.bind_ok hrun
  obtain ⟨hx₆, hs'⟩ := C.ofExcept_ok hx
  replace h₆ := h₆ _ hx₆
  rw [hs.2.1] at h₆
  replace hs := C.same_trans (C.same_trans hs ⟨hv, ht, he⟩) hs'
  obtain ⟨rfl, hs'⟩ := C.pure_ok hrun
  exact ⟨C.same_trans hs hs', Tables.eq_of h₁ h₂ h₃ h₄ h₅ h₆⟩

private theorem loadTablesWith_ok {s : sql.Session} {d d' : B.State} {t : Tables O}
    (hrun : B.Runs (loadTablesWith (sql.ops s) codec) d (.ok t) d') :
    C.Same d d' ∧ t = tables d ∧ t.indexed = true := by
  unfold loadTablesWith at hrun
  obtain ⟨rows, d₁, hrows, hrun⟩ := C.bind_ok hrun
  obtain ⟨hs, ht⟩ := C.loadRowsWith_ok hrows
  split at hrun
  · rename_i hindexed
    obtain ⟨rfl, hs'⟩ := C.pure_ok hrun
    exact ⟨C.same_trans hs hs', ht, hindexed⟩
  · exact (C.throw_ok hrun).elim

private theorem loadCanonicalWith_ok {s : sql.Session} {id : StudyId} {readOnly : Bool}
    {d d' : B.State} {st : Store}
    (hrun : B.Runs (loadCanonicalWith (sql.ops s).toSqlSession id readOnly) d (.ok st) d') :
    C.Same d d' ∧ B.key id = id ∧ ∃ x, x.id = id ∧ (B.view d).LoadsStudy x st := by
  unfold loadCanonicalWith at hrun
  obtain ⟨loaded, d₁, hload, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, x, hx, hfst, hloads⟩ := C.toSqlContract.loadLockedWith_sound hload
  obtain ⟨ht, he⟩ := (C.toSqlContract.kept C.kept s).1 id readOnly d loaded d₁ hload
  split at hrun
  · rename_i hid
    obtain ⟨rfl, hs⟩ := C.pure_ok hrun
    have hxid : x.id = id := hfst.symm.trans hid
    exact ⟨C.same_trans ⟨hv, ht, he⟩ hs, by rw [← hx, hxid], x, hxid, hloads⟩
  · exact (C.throw_ok hrun).elim

private theorem loadForWith_ok {s : sql.Session} {move : Move O} {d d' : B.State} {st : Store}
    (hrun : B.Runs (loadForWith (sql.ops s).toSqlSession move) d (.ok st) d') :
    C.Same d d' ∧ ∀ id, studyOf move = some id →
      B.key id = id ∧ ∃ x, x.id = id ∧ (B.view d).LoadsStudy x st := by
  unfold loadForWith at hrun
  split at hrun
  · rename_i id hmove
    obtain ⟨hs, hrest⟩ := C.loadCanonicalWith_ok hrun
    exact ⟨hs, fun i hi => by rw [hmove] at hi; cases hi; exact hrest⟩
  · rename_i hmove
    exact ⟨(C.pure_ok hrun).2, fun i hi => by rw [hmove] at hi; cases hi⟩

/-! ### Operations on a session -/

private theorem identityWith_keeps {d d' : B.State} {x : String}
    (hrun : B.Runs (identityWith : m String) d (.ok x) d') : tables d' = tables d := by
  unfold identityWith at hrun
  obtain ⟨a, d₁, ha, hrun⟩ := C.bind_ok hrun
  obtain ⟨b, d₂, hb, hrun⟩ := C.bind_ok hrun
  obtain ⟨c, d₃, hc, hrun⟩ := C.bind_ok hrun
  exact (C.pure_ok hrun).2.2.1.trans ((C.drawKeeps _ _ _ hc).1.trans
    ((C.drawKeeps _ _ _ hb).1.trans (C.drawKeeps _ _ _ ha).1))

private theorem register_keeps {s : sql.Session} {spec : StudySpec} {d d' : B.State}
    {x : StudyId}
    (hrun : B.Runs ((Runtime.register spec : SessionRuntime sql.toSqlBackend A.host StudyId) s)
      d (.ok x) d') : tables d' = tables d := by
  obtain ⟨id, d₁, hid, hrun⟩ := C.bind_ok hrun
  exact (((C.toSqlContract.kept C.kept s).2 A.host).2.1 _ _ _ _ _ hrun).1.trans
    (C.identityWith_keeps hid)

private theorem enroll_keeps {s : sql.Session} {id : StudyId} {unit : UnitId}
    {data : EnrollmentData} {d d' : B.State} {x : Enrollment}
    (hrun : B.Runs
      ((Runtime.enroll id unit data : SessionRuntime sql.toSqlBackend A.host Enrollment) s)
      d (.ok x) d') : tables d' = tables d := by
  obtain ⟨ticket, d₁, hdraw, hrun⟩ := C.bind_ok hrun
  exact (((C.toSqlContract.kept C.kept s).2 A.host).1 _ _ _ _ _ hrun).1.trans
    (C.drawKeeps _ _ _ hdraw).1

private theorem score_keeps {s : sql.Session} {id : StudyId} {unit : UnitId} {arm : Option Arm}
    {value : Rat} {d d' : B.State} {x : Unit}
    (hrun : B.Runs
      ((Runtime.score id unit arm value : SessionRuntime sql.toSqlBackend A.host Unit) s)
      d (.ok x) d') : tables d' = tables d :=
  (((C.toSqlContract.kept C.kept s).2 A.host).1 _ _ _ _ _ hrun).1

private theorem admit_keeps {s : sql.Session} {id : StudyId} {unit : UnitId} {d d' : B.State}
    {x : Option String}
    (hrun : B.Runs
      ((Runtime.admit id unit : SessionRuntime sql.toSqlBackend A.host (Option String)) s)
      d (.ok x) d') : tables d' = tables d :=
  (((C.toSqlContract.kept C.kept s).2 A.host).1 _ _ _ _ _ hrun).1

private theorem evaluate_keeps {s : sql.Session} {id : StudyId} {verdicts : List Verdict}
    {d d' : B.State} {x : Evaluation}
    (hrun : B.Runs
      ((Runtime.evaluate id verdicts : SessionRuntime sql.toSqlBackend A.host Evaluation) s)
      d (.ok x) d') : tables d' = tables d := by
  obtain ⟨evalId, d₁, hid, hrun⟩ := C.bind_ok hrun
  exact (((C.toSqlContract.kept C.kept s).2 A.host).2.2.1 _ _ _ _ _ _ hrun).1.trans
    (C.identityWith_keeps hid)

private theorem read_keeps {s : sql.Session} {id : StudyId} {d d' : B.State} {x : StudyView}
    (hrun : B.Runs ((Runtime.read id : SessionRuntime sql.toSqlBackend A.host StudyView) s)
      d (.ok x) d') : tables d' = tables d :=
  (((C.toSqlContract.kept C.kept s).2 A.host).2.2.2.2 _ _ _ _ _ hrun).1

/-! ### Running a plan -/

/-- What running a plan on a session needs of it: its operation keeps the
tables, and its reply reads the store `after` loads as the store the
operation left. -/
private def Runnable (s : sql.Session) (after : m Store) :
    Plan O (SessionRuntime sql.toSqlBackend A.host) → Prop
  | .call op finish =>
    (∀ d x d', B.Runs (op s) d (.ok x) d' → tables d' = tables d) ∧
      ∀ d st d', B.Runs after d (.ok st) d' →
        C.Same d d' ∧ ∀ x, finish x st = finish x (B.view d)
  | _ => True

private theorem runnable (s : sql.Session) (move : Move O) (st st' : Store) (j : Journal O) :
    C.Runnable s (loadAfterWith (sql.ops s).toSqlSession move st') (planOn sql A st j move) := by
  have hpure : ∀ {α : Type} (finish : α → Store → Reply × Journal O),
      (∀ x st₁ st₂, finish x st₁ = finish x st₂) →
      ∀ d st₀ d', B.Runs (pure st' : m Store) d (.ok st₀) d' →
        C.Same d d' ∧ ∀ x, finish x st₀ = finish x (B.view d) :=
    fun finish hf d st₀ d' hrun => ⟨(C.pure_ok hrun).2, fun x => hf x _ _⟩
  cases move with
  | actor a =>
    cases a with
    | register spec =>
      simp only [planOn, actorPlan, loadAfterWith]
      split
      · exact And.intro (fun d x d' hrun => C.register_keeps hrun) (hpure _ fun _ _ _ => rfl)
      · trivial
    | requestEnrollment id unit idx data =>
      simp only [planOn, actorPlan, loadAfterWith]
      split
      · split
        · exact And.intro (fun d x d' hrun => C.enroll_keeps hrun) (hpure _ fun _ _ _ => rfl)
        · trivial
      · trivial
    | pause id =>
      simp only [planOn, actorPlan, pausePlan]
      split <;> trivial
    | continueStudy id =>
      simp only [planOn, actorPlan, pausePlan]
      split <;> trivial
    | submitVerdicts id vs =>
      simp only [planOn, actorPlan, loadAfterWith]
      split
      · refine And.intro (fun d x d' hrun => C.evaluate_keeps hrun) fun d st₀ d' hrun => ?_
        obtain ⟨hs, -, y, hy, hl⟩ := C.loadCanonicalWith_ok hrun
        refine ⟨hs, fun x => ?_⟩
        obtain ⟨h₁, -, -, h₄, -⟩ := hl.reads
        have h₀ : (B.view d).study y.id = some y := hl.1
        subst hy
        simp only [h₁, h₀, h₄]
      · trivial
    | inspect id =>
      simp only [planOn, actorPlan, loadAfterWith]
      split
      · exact And.intro (fun d x d' hrun => C.read_keeps hrun) (hpure _ fun _ _ _ => rfl)
      · trivial
  | trusted t =>
    cases t with
    | offer u data =>
      simp only [planOn, trustedPlan]
      split <;> trivial
    | release u => trivial
    | finalizeOutcome id u a o =>
      simp only [planOn, trustedPlan, finalizePlan, loadAfterWith]
      split
      · split
        · split
          · trivial
          · exact And.intro (fun d x d' hrun => C.score_keeps hrun) (hpure _ fun _ _ _ => rfl)
        · trivial
      · trivial
    | settlePrefix id =>
      simp only [planOn, trustedPlan]
      split <;> trivial

private theorem drain_ok {s : sql.Session} {id : StudyId} {es : List Enrollment}
    {d d' : B.State} {w : Unit}
    (hrun : B.Runs (es.forM (settleWith sql A s id)) d (.ok w) d') :
    tables d' = tables d ∧
      Drain (sessionStorage B sql.toSqlBackend A.host) id (sessionOf B sql A d) es
        (sessionOf B sql A d') := by
  induction es generalizing d with
  | nil =>
    have hrun : B.Runs (pure () : m Unit) d (.ok w) d' := hrun
    have hs := (C.pure_ok hrun).2
    rw [sessionOf_eq hs.1]
    exact ⟨hs.2.1, .nil⟩
  | cons e es ih =>
    have hrun : B.Runs (settleWith sql A s id e >>= fun _ => es.forM (settleWith sql A s id))
        d (.ok w) d' := hrun
    obtain ⟨_, d₁, hfirst, hrest⟩ := C.bind_ok hrun
    unfold settleWith at hfirst
    obtain ⟨r, d₀, hop, hfirst⟩ := C.bind_ok hfirst
    cases r with
    | some rule => exact (C.throw_ok hfirst).elim
    | none =>
      have hs := (C.pure_ok hfirst).2
      obtain ⟨ht, hdrain⟩ := ih hrest
      refine ⟨ht.trans (hs.2.1.trans (C.admit_keeps hop)), .cons ?_ hdrain⟩
      exact ⟨s, d, d₀, rfl, hs.1.symm, hop⟩

/-- A returning run of a plan on a session keeps the tables and is a run of
the plan on the stores of the backend. -/
private theorem executeWith_ok {s : sql.Session} {after : m Store} {j : Journal O}
    {pl : Plan O (SessionRuntime sql.toSqlBackend A.host)} {d d' : B.State}
    {r : Reply × Journal O} (hpl : C.Runnable s after pl)
    (hrun : B.Runs (executeWith sql A s after j pl) d (.ok r) d') :
    tables d' = tables d ∧
      pl.Runs ⟨sessionOf B sql A d, j⟩ r.1 ⟨sessionOf B sql A d', r.2⟩ := by
  cases pl with
  | refused => exact (C.throw_ok hrun).elim
  | localUpdate j' =>
    obtain ⟨rfl, hs⟩ := C.pure_ok hrun
    rw [sessionOf_eq hs.1]
    exact ⟨hs.2.1, rfl, rfl⟩
  | call op finish =>
    obtain ⟨hkeeps, hafter⟩ := hpl
    obtain ⟨x, d₁, hop, hrun⟩ := C.bind_ok hrun
    obtain ⟨st, d₂, hst, hrun⟩ := C.bind_ok hrun
    obtain ⟨rfl, hs⟩ := C.pure_ok hrun
    obtain ⟨hs', hfinish⟩ := hafter d₁ st d₂ hst
    rw [sessionOf_eq (hs.1.trans hs'.1), hfinish x]
    exact ⟨hs.2.1.trans (hs'.2.1.trans (hkeeps d x d₁ hop)), x, sessionOf B sql A d₁,
      ⟨s, d, d₁, rfl, rfl, hop⟩, rfl, rfl⟩
  | drain id es =>
    obtain ⟨_, d₁, hdrain, hrun⟩ := C.bind_ok hrun
    obtain ⟨rfl, hs⟩ := C.pure_ok hrun
    obtain ⟨ht, hdrain⟩ := C.drain_ok hdrain
    rw [sessionOf_eq hs.1]
    exact ⟨hs.2.1.trans ht, hdrain, rfl, rfl⟩

/-! ### Journal writes -/

/-- A returning run of an insert of encoded parameters: the parameters and
the run of the insert. -/
private theorem insert_ok {α β : Type} {e : Except Store.Error α} {f : α → m β} {d d' : B.State}
    {w : Unit}
    (hrun : B.Runs (do let p ← MonadExcept.ofExcept e; let _ ← f p; pure ()) d (.ok w) d') :
    ∃ p c d₁ d₂, e = .ok p ∧ C.Same d d₁ ∧ B.Runs (f p) d₁ (.ok c) d₂ ∧ C.Same d₂ d' := by
  obtain ⟨p, d₁, hp, hrun⟩ := C.bind_ok hrun
  obtain ⟨hp, hs₁⟩ := C.ofExcept_ok hp
  obtain ⟨c, d₂, hq, hrun⟩ := C.bind_ok hrun
  exact ⟨p, c, d₁, d₂, hp, hs₁, hq, (C.pure_ok hrun).2⟩

private theorem writeOfferWith_ok {s : sql.Session} {t : Tables O} {x : Offer} {d d' : B.State}
    {w : Unit} (ht : tables d = t) (hrun : B.Runs (writeOfferWith (sql.ops s) t x) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' = { t with offers := t.offers ++ [(nextKey (t.offers.map (·.1)), x)] } := by
  unfold writeOfferWith at hrun
  obtain ⟨p, c, d₁, d₂, hp, hs₁, hq, hs₂⟩ := C.insert_ok hrun
  obtain ⟨row, hrow, hdec⟩ := offerOfRow_offerParams hp
  obtain ⟨hv, -, hins⟩ := C.insertProtocolOffer s p d₁ c d₂ hq
  have ht₁ : tables d₁ = t := hs₁.2.1.trans ht
  have ht₂ := hins row _ hrow hdec fun y hy =>
    lt_nextKey_map (l := t.offers) (by rw [← ht₁]; exact hy)
  exact ⟨hs₂.1.trans (hv.trans hs₁.1), by rw [hs₂.2.1, ht₂, ht₁]⟩

private theorem writeReleaseWith_ok {s : sql.Session} {t : Tables O} {unit : UnitId}
    {d d' : B.State} {w : Unit} (ht : tables d = t)
    (hrun : B.Runs (writeReleaseWith (sql.ops s) t unit) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' = { t with releases := t.releases ++ [(nextKey (t.releases.map (·.1)), unit)] } := by
  unfold writeReleaseWith at hrun
  obtain ⟨p, c, d₁, d₂, hp, hs₁, hq, hs₂⟩ := C.insert_ok hrun
  obtain ⟨row, hrow, hdec⟩ := releaseOfRow_releaseParams hp
  obtain ⟨hv, -, hins⟩ := C.insertProtocolRelease s p d₁ c d₂ hq
  have ht₁ : tables d₁ = t := hs₁.2.1.trans ht
  have ht₂ := hins row _ hrow hdec fun y hy =>
    lt_nextKey_map (l := t.releases) (by rw [← ht₁]; exact hy)
  exact ⟨hs₂.1.trans (hv.trans hs₁.1), by rw [hs₂.2.1, ht₂, ht₁]⟩

private theorem writeDeliveryWith_ok {s : sql.Session} {t : Tables O} {x : Delivery O}
    {d d' : B.State} {w : Unit} (ht : tables d = t) (hkey : B.key x.study = x.study)
    (hrun : B.Runs (writeDeliveryWith (sql.ops s) codec t x) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' =
        { t with deliveries := t.deliveries ++ [(nextKey (t.deliveries.map (·.1)), x)] } := by
  unfold writeDeliveryWith at hrun
  obtain ⟨p, c, d₁, d₂, hp, hs₁, hq, hs₂⟩ := C.insert_ok hrun
  obtain ⟨row, hrow, hdec⟩ := deliveryOfRow_deliveryParams hp
  obtain ⟨hv, -, hins⟩ := C.insertProtocolDelivery s p d₁ c d₂ hq
  have ht₁ : tables d₁ = t := hs₁.2.1.trans ht
  have ht₂ := hins row _ hrow hdec fun y hy =>
    lt_nextKey_map (l := t.deliveries) (by rw [← ht₁]; exact hy)
  refine ⟨hs₂.1.trans (hv.trans hs₁.1), ?_⟩
  rw [hs₂.2.1, ht₂, ht₁]
  simp only [hkey]

/-- A commitment of a study is appended beyond the commitments of `t`, an
allocation one stored for the study at the ordinal. -/
private theorem writeCommitmentWith_ok {s : sql.Session} {t : Tables O} {id : StudyId}
    {c : Commitment} {ordinal : Nat} {d d' : B.State} {w : Unit}
    (ht : (tables d).commitments = t.commitments) (hkey : B.key id = id)
    (hc : ∀ a, c = .allocation a →
      (∃ q, allocationParams id ordinal a = .ok q) ∧ (ordinal, a) ∈ (tables d).allocations id)
    (hrun : B.Runs (writeCommitmentWith (sql.ops s) t id c ordinal) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' = { tables d with
        commitments := (tables d).commitments ++ [(nextKey (t.commitments.map (·.1)), id, c)] } := by
  unfold writeCommitmentWith at hrun
  obtain ⟨p, r, d₁, d₂, hp, hs₁, hq, hs₂⟩ := C.insert_ok hrun
  obtain ⟨hv, -, hins⟩ := C.insertProtocolCommitment s p d₁ r d₂ hq
  have hkeys : ∀ y ∈ (tables d₁).commitments, y.1 < nextKey (t.commitments.map (·.1)) :=
    fun y hy => lt_nextKey_map (l := t.commitments) (by rw [← ht, ← hs₁.2.1]; exact hy)
  have ht₂ : tables d₂ = { tables d₁ with
      commitments :=
        (tables d₁).commitments ++ [(nextKey (t.commitments.map (·.1)), B.key id, c)] } := by
    cases c with
    | registration n =>
      obtain ⟨row, hrow, hdec⟩ := commitmentOfRow_registration hp
      exact hins row _ (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        hdec (fun a ha => by cases ha) hkeys
    | allocation a =>
      obtain ⟨⟨q, hq'⟩, hmem⟩ := hc a rfl
      obtain ⟨row, hrow, hdec, hord, hnat⟩ := commitmentOfRow_allocation hp hq'
      refine hins row _ (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        hdec (fun a' ha' => ⟨q.ordinal, ordinal, hord, hnat, ?_⟩) hkeys
      cases ha'
      show (ordinal, a) ∈ (tables d₁).allocations (B.key id)
      rw [hs₁.2.1, hkey]
      exact hmem
  exact ⟨hs₂.1.trans (hv.trans hs₁.1), by rw [hs₂.2.1, ht₂, hs₁.2.1, hkey]⟩

private theorem writeRegistrationWith_ok {s : sql.Session} {t : Tables O} {id : StudyId}
    {d d' : B.State} {w : Unit} (ht : tables d = t) (hkey : B.key id = id)
    (hrun : B.Runs (writeRegistrationWith (sql.ops s) t id) d (.ok w) d') :
    B.view d' = B.view d ∧ t.allocations id = [] ∧
      tables d' = { t with
        studies := fun i => if i = id then some (t.offers.length, false) else t.studies i
        commitments := t.commitments ++
          [(nextKey (t.commitments.map (·.1)), id, .registration t.offers.length)] } := by
  unfold writeRegistrationWith at hrun
  obtain ⟨p, d₁, hp, hrun⟩ := C.bind_ok hrun
  obtain ⟨hp, hs₁⟩ := C.ofExcept_ok hp
  obtain ⟨c, d₂, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨row, hrow, hdec⟩ := metaOfRow_metaParams hp
  obtain ⟨hv, -, hins⟩ := C.insertProtocolStudy s p d₁ c d₂ hq
  have ht₁ : tables d₁ = t := hs₁.2.1.trans ht
  obtain ⟨-, hnone, ht₂⟩ := hins row _ hrow hdec
  have hnone : (tables d₁).allocations (B.key id) = [] := hnone
  have ht₂ : tables d₂ = { tables d₁ with
      studies := fun i =>
        if i = B.key id then some (t.offers.length, false) else (tables d₁).studies i } := ht₂
  rw [ht₁, hkey] at hnone ht₂
  obtain ⟨hv', ht₃⟩ := C.writeCommitmentWith_ok (t := t) (by rw [ht₂]) hkey
    (fun a ha => by cases ha) hrun
  exact ⟨hv'.trans (hv.trans hs₁.1), hnone, by rw [ht₃, ht₂]⟩

private theorem writeAllocationWith_ok {s : sql.Session} {t : Tables O} {id : StudyId}
    {a : AllocationRecord} {d d' : B.State} {w : Unit} (ht : tables d = t)
    (hkey : B.key id = id) (hoffer : (a.sourceIdx, a.offer) ∈ t.offers)
    (hrun : B.Runs (writeAllocationWith (sql.ops s) t id a) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' = { t with
        allocations := fun i =>
          if i = id then t.allocations i ++ [(nextKey ((t.allocations id).map (·.1)), a)]
          else t.allocations i
        commitments := t.commitments ++
          [(nextKey (t.commitments.map (·.1)), id, .allocation a)] } := by
  unfold writeAllocationWith at hrun
  obtain ⟨p, d₁, hp, hrun⟩ := C.bind_ok hrun
  obtain ⟨hp, hs₁⟩ := C.ofExcept_ok hp
  obtain ⟨c, d₂, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨row, hrow, hdec⟩ := allocationOfRow_allocationParams hp
  obtain ⟨hv, -, hins⟩ := C.insertProtocolAllocation s p d₁ c d₂ hq
  have ht₁ : tables d₁ = t := hs₁.2.1.trans ht
  have ht₂ : tables d₂ = { tables d₁ with
      allocations := fun i =>
        if i = B.key id then
          (tables d₁).allocations i ++ [(nextKey ((t.allocations id).map (·.1)), a)]
        else (tables d₁).allocations i } :=
    hins row _ (by rw [hrow]) hdec (by rw [ht₁]; exact hoffer) fun y hy =>
      lt_nextKey_map (l := t.allocations id)
        (by rw [← ht₁, ← hkey]; exact hy)
  rw [ht₁, hkey] at ht₂
  obtain ⟨hv', ht₃⟩ := C.writeCommitmentWith_ok (t := t) (by rw [ht₂]) hkey
    (fun a' ha' => by
      cases ha'
      refine ⟨⟨p, hp⟩, ?_⟩
      rw [ht₂]
      simp)
    hrun
  exact ⟨hv'.trans (hv.trans hs₁.1), by rw [ht₃, ht₂]⟩

private theorem writePausedWith_ok {s : sql.Session} {t : Tables O} {id : StudyId}
    {paused : Bool} {x : Nat × Bool} {d d' : B.State} {w : Unit} (ht : tables d = t)
    (hkey : B.key id = id) (hx : t.studies id = some x)
    (hrun : B.Runs (writePausedWith (sql.ops s) id paused) d (.ok w) d') :
    B.view d' = B.view d ∧
      tables d' = { t with
        studies := fun i => if i = id then some (x.1, paused) else t.studies i } := by
  unfold writePausedWith at hrun
  obtain ⟨c, d₁, hq, hrun⟩ := C.bind_ok hrun
  obtain ⟨hv, -, hupd⟩ := C.updateProtocolPaused s _ d c d₁ hq
  split at hrun
  · rename_i htag
    have hs := (C.pure_ok hrun).2
    have ht₁ : tables d₁ = { tables d with
        studies := fun i =>
          if i = B.key id then some (x.1, paused) else (tables d).studies i } :=
      hupd (eq_of_beq htag) x
        (show (tables d).studies (B.key id) = some x by rw [ht, hkey]; exact hx)
    exact ⟨hs.1.trans hv, by rw [hs.2.1, ht₁, ht, hkey]⟩
  · exact (C.throw_ok hrun).elim

/-- The journal writes of a step leave the store as it is and store the
journal the step returned. -/
private theorem persistWith_ok {s : sql.Session} {move : Move O} {reply : Reply}
    {j' : Journal O} {t : Tables O} {d₀ d d' : B.State} {w : Unit}
    (hinv : (⟨sessionOf B sql A d₀, t.journal⟩ : ProtocolState O _).Invariant A)
    (hstep : ProtocolStep A ⟨sessionOf B sql A d₀, t.journal⟩ move reply
      ⟨sessionOf B sql A d, j'⟩)
    (ht : tables d = t) (hindexed : t.indexed = true)
    (hkey : ∀ id, studyOf move = some id → B.key id = id)
    (hrun : B.Runs (persistWith (sql.ops s) codec t move reply j') d (.ok w) d') :
    B.view d' = B.view d ∧ (tables d').journal = j' := by
  have sound := C.toSqlContract.sessionSound A.host
  have hfacts := (hstep.sound sound hinv).1
  have hkeep : ∀ {d d' : B.State} {w : Unit}, j' = t.journal → tables d = t →
      B.Runs (pure () : m Unit) d (.ok w) d' → B.view d' = B.view d ∧ (tables d').journal = j' :=
    fun hj ht hrun => ⟨(C.pure_ok hrun).2.1, by rw [(C.pure_ok hrun).2.2.1, ht, hj]⟩
  cases move with
  | actor a =>
    cases a with
    | register spec =>
      simp only [ProtocolStep, plan, actorPlan] at hstep
      split at hstep
      · obtain ⟨id, b, -, hreply, hq⟩ := hstep
        have hreply : reply = .registered id := hreply
        have hj : j' = t.journal.register id := congrArg ProtocolState.journal hq
        subst hreply
        obtain ⟨st, hmem, rfl⟩ := (hfacts.registered id).mp
          (by rw [hj]; simp [Journal.register, Journal.setMeta])
        have hkey' : B.key st.id = st.id := C.keyFixed d st hmem
        obtain ⟨hv, hempty, ht'⟩ := C.writeRegistrationWith_ok ht hkey' hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        refine journal_eq rfl
          (by simp [Tables.journal, Journal.register, Journal.setMeta, Journal.sourceCursor])
          (fun i => ?_) rfl rfl
        by_cases hi : i = st.id
        · subst hi
          simp [Tables.journal, Journal.register, Journal.setMeta, Journal.sourceCursor, hempty]
        · simp [Tables.journal, Journal.register, Journal.setMeta, hi]
      · exact False.elim hstep
    | requestEnrollment id unit idx data =>
      obtain ⟨st, e, info, -, hmeta, -, -, hoffer, -, -, -, -, hj⟩ := hstep.request sound hinv
      have hj : j' = t.journal.allocate id info ⟨unit, data⟩ idx
          (inputs (B.view d₀) st).length := hj
      have hlast : (j'.meta id).bind (·.allocations.getLast?) =
          some ⟨⟨unit, data⟩, idx, (inputs (B.view d₀) st).length, t.journal.deliveries.length⟩ := by
        rw [hj]
        simp [Journal.allocate, Journal.setMeta]
      have hrun : B.Runs
          (match (j'.meta id).bind (·.allocations.getLast?) with
            | some a => writeAllocationWith (sql.ops s) t id a
            | none => throw (.corrupt "protocol_allocations" "ordinal" "no allocation"))
          d (.ok w) d' := hrun
      rw [hlast] at hrun
      obtain ⟨hv, ht'⟩ := C.writeAllocationWith_ok ht (hkey id rfl)
        (mem_offers_of_indexed hindexed hoffer) hrun
      obtain ⟨r, hr, hinfo⟩ := Option.map_eq_some_iff.mp
        (show (t.studies id).map _ = some info from hmeta)
      refine ⟨hv, ?_⟩
      rw [ht', hj]
      refine journal_eq rfl (by simp [Tables.journal, Journal.allocate, Journal.setMeta])
        (fun i => ?_) rfl rfl
      by_cases hi : i = id
      · subst hi
        simp [Tables.journal, Journal.allocate, Journal.setMeta, hr, ← hinfo]
      · simp [Tables.journal, Journal.allocate, Journal.setMeta, hi]
    | pause id =>
      simp only [ProtocolStep, plan, actorPlan, pausePlan] at hstep
      split at hstep
      · rename_i st info hs hm
        obtain ⟨-, hq⟩ := hstep
        have hj : j' = t.journal.setMeta id { info with paused := true } :=
          congrArg ProtocolState.journal hq
        obtain ⟨r, hr, hinfo⟩ := Option.map_eq_some_iff.mp
          (show (t.studies id).map _ = some info from hm)
        obtain ⟨hv, ht'⟩ := C.writePausedWith_ok ht (hkey id rfl) hr hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        refine journal_eq rfl rfl (fun i => ?_) rfl rfl
        by_cases hi : i = id
        · subst hi
          simp [Tables.journal, Journal.setMeta, ← hinfo]
        · simp [Tables.journal, Journal.setMeta, hi]
      · exact False.elim hstep
    | continueStudy id =>
      simp only [ProtocolStep, plan, actorPlan, pausePlan] at hstep
      split at hstep
      · rename_i st info hs hm
        obtain ⟨-, hq⟩ := hstep
        have hj : j' = t.journal.setMeta id { info with paused := false } :=
          congrArg ProtocolState.journal hq
        obtain ⟨r, hr, hinfo⟩ := Option.map_eq_some_iff.mp
          (show (t.studies id).map _ = some info from hm)
        obtain ⟨hv, ht'⟩ := C.writePausedWith_ok ht (hkey id rfl) hr hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        refine journal_eq rfl rfl (fun i => ?_) rfl rfl
        by_cases hi : i = id
        · subst hi
          simp [Tables.journal, Journal.setMeta, ← hinfo]
        · simp [Tables.journal, Journal.setMeta, hi]
      · exact False.elim hstep
    | submitVerdicts id vs =>
      simp only [ProtocolStep, plan, actorPlan] at hstep
      split at hstep
      · obtain ⟨e, b, -, -, hq⟩ := hstep
        have hj : j' = t.journal := by
          have := congrArg ProtocolState.journal hq
          dsimp only at this
          split at this <;> exact this
        exact hkeep hj ht hrun
      · exact False.elim hstep
    | inspect id =>
      simp only [ProtocolStep, plan, actorPlan] at hstep
      split at hstep
      · obtain ⟨v, b, -, -, hq⟩ := hstep
        exact hkeep (congrArg ProtocolState.journal hq) ht hrun
      · exact False.elim hstep
  | trusted a =>
    cases a with
    | offer u data =>
      simp only [ProtocolStep, plan, trustedPlan] at hstep
      split at hstep
      · exact False.elim hstep
      · obtain ⟨-, hq⟩ := hstep
        have hj : j' = { t.journal with offers := t.journal.offers ++ [⟨u, data⟩] } :=
          congrArg ProtocolState.journal hq
        obtain ⟨hv, ht'⟩ := C.writeOfferWith_ok ht hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        exact journal_eq (by simp [Tables.journal]) rfl (fun _ => rfl) rfl rfl
    | release u =>
      obtain ⟨-, hq⟩ := hstep
      have hj : j' = t.journal.releaseUnit u := congrArg ProtocolState.journal hq
      have hrun : B.Runs
          (if u ∈ t.journal.released then pure () else writeReleaseWith (sql.ops s) t u)
          d (.ok w) d' := hrun
      split at hrun
      · rename_i hmem
        exact hkeep (by simp only [hj, Journal.releaseUnit, hmem, ↓reduceIte]) ht hrun
      · rename_i hmem
        obtain ⟨hv, ht'⟩ := C.writeReleaseWith_ok ht hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        simp only [Journal.releaseUnit, hmem, ↓reduceIte]
        exact journal_eq rfl rfl (fun _ => rfl) (by simp [Tables.journal]) rfl
    | finalizeOutcome id u a o =>
      obtain ⟨-, -, hj, -, -⟩ := finalize_effect sound hinv ⟨u, a, o⟩ hstep
      have hj : j' = t.journal.finalize id ⟨u, a, o⟩ := hj
      have hrun : B.Runs
          (if (t.journal.deliveredOutcomes id u a).isSome then pure ()
            else writeDeliveryWith (sql.ops s) codec t ⟨⟨u, a, o⟩, id⟩)
          d (.ok w) d' := hrun
      split at hrun
      · rename_i hold
        exact hkeep (by simp only [hj, Journal.finalize, hold, ↓reduceIte]) ht hrun
      · rename_i hnew
        obtain ⟨hv, ht'⟩ := C.writeDeliveryWith_ok ht (hkey id rfl) hrun
        refine ⟨hv, ?_⟩
        rw [ht', hj]
        simp only [Journal.finalize, hnew]
        exact journal_eq rfl rfl (fun _ => rfl) rfl (by simp [Tables.journal, Journal.record])
    | settlePrefix id =>
      simp only [ProtocolStep, plan, trustedPlan] at hstep
      split at hstep
      · exact False.elim hstep
      · obtain ⟨-, -, hj⟩ := hstep
        exact hkeep hj ht hrun

/-! ### Moves -/

/-- A returning run of the body of a writing move, from a state with the
invariant, is a step of the move; a request for enrollment replies with an
enrollment under the next ticket of the raw tape. -/
private theorem writeMoveWith_ok {s : sql.Session} {move : Move O} {d d' : B.State}
    {reply : Reply} (hinv : (stateOf B sql A tables d).Invariant A)
    (hrun : B.Runs (writeMoveWith sql A codec move s) d (.ok reply) d') :
    ProtocolStep A (stateOf B sql A tables d) move reply (stateOf B sql A tables d') ∧
      ∀ id unit idx data, move = .actor (.requestEnrollment id unit idx data) →
        ∃ e, reply = .enrolled e ∧ e.ticket = (entropy d).raw (entropy d).drawn := by
  unfold writeMoveWith at hrun
  obtain ⟨_, d₁, hlock, hrun⟩ := C.bind_ok hrun
  have hs₁ := C.lockWith_ok hlock
  obtain ⟨t, d₂, hload, hrun⟩ := C.bind_ok hrun
  obtain ⟨hs₂, ht, hindexed⟩ := C.loadTablesWith_ok hload
  obtain ⟨st, d₃, hfor, hrun⟩ := C.bind_ok hrun
  obtain ⟨hs₃, hloaded⟩ := C.loadForWith_ok hfor
  obtain ⟨r, d₄, hexec, hrun⟩ := C.bind_ok hrun
  obtain ⟨w, d₅, hpersist, hrun⟩ := C.bind_ok hrun
  obtain ⟨rfl, hs₅⟩ := C.pure_ok hrun
  have hs : C.Same d d₃ := C.same_trans (C.same_trans hs₁ hs₂) hs₃
  obtain rfl : t = tables d := ht.trans hs₁.2.1
  have hplan : planOn sql A st (tables d).journal move =
      plan A (stateOf B sql A tables d) move := by
    have hon : planOn sql A st (tables d).journal move =
        planOn sql A (B.view d) (tables d).journal move := by
      cases hmove : studyOf move with
      | none => exact planOn_none sql A hmove _ _ _
      | some id =>
        obtain ⟨-, x, hx, hl⟩ := hloaded id hmove
        rw [(C.same_trans hs₁ hs₂).1] at hl
        exact planOn_loaded sql A hinv.invariant hl (hmove.trans (by rw [hx])) _
    rw [hon]
    cases move <;> rfl
  obtain ⟨ht₄, hruns⟩ := C.executeWith_ok (C.runnable s move st st (tables d).journal) hexec
  rw [hplan, sessionOf_eq hs.1] at hruns
  have hstep : ProtocolStep A (stateOf B sql A tables d) move r.1
      ⟨sessionOf B sql A d₄, r.2⟩ := hruns
  obtain ⟨hv₅, hj⟩ := C.persistWith_ok (d₀ := d) hinv hstep (ht₄.trans hs.2.1) hindexed
    (fun id hid => (hloaded id hid).1) hpersist
  have hq : stateOf B sql A tables d' = ⟨sessionOf B sql A d₄, r.2⟩ := by
    show (⟨sessionOf B sql A d', (tables d').journal⟩ : ProtocolState O _) = _
    rw [sessionOf_eq (hs₅.1.trans hv₅), hs₅.2.1, hj]
  refine ⟨hq ▸ hstep, ?_⟩
  rintro id unit idx data rfl
  simp only [planOn, actorPlan] at hexec
  split at hexec
  · split at hexec
    · obtain ⟨x, d₆, hop, hrest⟩ := C.bind_ok hexec
      obtain ⟨st', d₇, -, hrest⟩ := C.bind_ok hrest
      obtain ⟨rfl, -⟩ := C.pure_ok hrest
      obtain ⟨d₈, hdraw, -⟩ := C.toSqlContract.sessionEnroll_ticket hop
      refine ⟨x, rfl, ?_⟩
      rw [← hs.2.2]
      exact ((C.drawKeeps _ _ _ hdraw).2 _ rfl).1
    · exact (C.throw_ok hexec).elim
  · exact (C.throw_ok hexec).elim

/-- An `inspect` leaves the store and the journal as they are and, when it
returns from a state with the invariant, is a step replying what it returns. -/
private theorem inspect_ok {id : StudyId} {d d' : B.State} {r : Except Store.Error Reply}
    (hinv : (stateOf B sql A tables d).Invariant A)
    (hrun : B.Runs (sql.transact true (inspectWith sql A id)) d r d') :
    stateOf B sql A tables d' = stateOf B sql A tables d ∧
      ∀ reply, r = .ok reply →
        ProtocolStep A (stateOf B sql A tables d) (.actor (.inspect id)) reply
          (stateOf B sql A tables d') := by
  obtain ⟨hv, hbody⟩ := C.snapshot _ d r d' hrun
  have hsame : stateOf B sql A tables d' = stateOf B sql A tables d :=
    stateOf_eq hv (C.snapshotKeeps _ d r d' hrun)
  refine ⟨hsame, fun reply hr => ?_⟩
  obtain ⟨s, d₃, hbody⟩ := hbody reply hr
  unfold inspectWith at hbody
  obtain ⟨st, d₁, hload, hbody⟩ := C.bind_ok hbody
  obtain ⟨hs₁, -, x, hx, hl⟩ := C.loadCanonicalWith_ok hload
  obtain ⟨res, d₂, hexec, hbody⟩ := C.bind_ok hbody
  obtain ⟨rfl, -⟩ := C.pure_ok hbody
  have hon : planOn sql A st {} (.actor (.inspect id)) =
      planOn sql A (B.view d) {} (.actor (.inspect id)) :=
    planOn_loaded sql A hinv.invariant hl (by rw [hx]; rfl) _
  obtain ⟨-, hruns⟩ := C.executeWith_ok
    (C.runnable s (.actor (.inspect id)) st st {}) hexec
  rw [hon, sessionOf_eq hs₁.1] at hruns
  rw [hsame]
  simp only [planOn, actorPlan] at hruns
  simp only [ProtocolStep, plan, actorPlan]
  have hstore : (stateOf B sql A tables d).store = B.view d := rfl
  rw [hstore]
  split at hruns
  · rename_i hsome
    rw [ite_eq_left hsome]
    obtain ⟨v, b, hcall, hreply, hq⟩ := hruns
    have hb : b = sessionOf B sql A d := by
      have hread := (C.toSqlContract.sessionSound A.host).read id _ _ _ hcall
      exact Subtype.ext hread
    rw [hb] at hcall
    exact ⟨v, sessionOf B sql A d, hcall, hreply, rfl⟩
  · exact False.elim hruns

end Runs

/-- A move over the checked queries is rolled back, or is a protocol step.
From a state whose store and journal have the invariant of the protocol,
every run of `runMoveWith` either leaves the store and the journal as they
are and does not return, or is a step of the move on the store and the
journal the backend holds, so the state it leaves has the invariant; a run
that returns returns the reply of the step. -/
theorem runMove_sound (C : ProtocolSqlContract B sql codec tables entropy) {move : Move O}
    {d d' : B.State} {r : Except Store.Error Reply}
    (hinv : (stateOf B sql A tables d).Invariant A)
    (hrun : B.Runs (runMoveWith sql A codec move) d r d') :
    (stateOf B sql A tables d' = stateOf B sql A tables d ∧ ∀ reply, r ≠ .ok reply) ∨
      ∃ reply, ProtocolStep A (stateOf B sql A tables d) move reply (stateOf B sql A tables d') ∧
        ∀ b, r = .ok b → b = reply := by
  have hwrite : B.Runs (sql.transact false (writeMoveWith sql A codec move)) d r d' →
      (stateOf B sql A tables d' = stateOf B sql A tables d ∧ ∀ reply, r ≠ .ok reply) ∨
        ∃ reply, ProtocolStep A (stateOf B sql A tables d) move reply
          (stateOf B sql A tables d') ∧ ∀ b, r = .ok b → b = reply := fun hrun => by
    rcases C.commitKeeps _ d r d' hrun with ⟨hv, ht, hr⟩ | ⟨s, a, hbody, hr⟩
    · exact Or.inl ⟨stateOf_eq hv ht, hr⟩
    · exact Or.inr ⟨a, (C.writeMoveWith_ok hinv hbody).1, hr⟩
  cases move with
  | trusted t => exact hwrite hrun
  | actor a =>
    cases a with
    | inspect id =>
      obtain ⟨hsame, hstep⟩ := C.inspect_ok hinv hrun
      cases r with
      | error e => exact Or.inl ⟨hsame, fun _ h => nomatch h⟩
      | ok reply => exact Or.inr ⟨reply, hstep reply rfl, fun b hb => (Except.ok.inj hb).symm⟩
    | _ => exact hwrite hrun

/-- A request for enrollment that commits enrolls under the next ticket of
the raw tape. From a state with the invariant, every run of a request either
leaves the store and the journal as they are and does not return, or is a
step replying with an enrollment whose ticket is the raw ticket at the
number of tickets drawn before the run; a run that returns returns that
reply. -/
theorem runMove_enroll_ticket (C : ProtocolSqlContract B sql codec tables entropy)
    {id : StudyId} {unit : UnitId} {idx : Nat} {data : EnrollmentData} {d d' : B.State}
    {r : Except Store.Error Reply} (hinv : (stateOf B sql A tables d).Invariant A)
    (hrun : B.Runs (runMoveWith sql A codec (.actor (.requestEnrollment id unit idx data)))
      d r d') :
    (stateOf B sql A tables d' = stateOf B sql A tables d ∧ ∀ reply, r ≠ .ok reply) ∨
      ∃ e, ProtocolStep A (stateOf B sql A tables d)
          (.actor (.requestEnrollment id unit idx data)) (.enrolled e)
          (stateOf B sql A tables d') ∧
        e.ticket = (entropy d).raw (entropy d).drawn ∧ ∀ b, r = .ok b → b = .enrolled e := by
  have hrun : B.Runs (sql.transact false
      (writeMoveWith sql A codec (.actor (.requestEnrollment id unit idx data)))) d r d' := hrun
  rcases C.commitKeeps _ d r d' hrun with ⟨hv, ht, hr⟩ | ⟨s, a, hbody, hr⟩
  · exact Or.inl ⟨stateOf_eq hv ht, hr⟩
  · obtain ⟨hstep, hticket⟩ := C.writeMoveWith_ok hinv hbody
    obtain ⟨e, rfl, he⟩ := hticket id unit idx data rfl
    exact Or.inr ⟨e, hstep, he, hr⟩

/-- A resumption of the runtime over the checked queries, which draws an
identity and reads on a snapshot, leaves the store and the journal as they
are, whatever it returns. -/
theorem resume_keeps (C : ProtocolSqlContract B sql codec tables entropy) {id : StudyId}
    {d d' : B.State} {r : Except Store.Error Evaluation}
    (hrun : B.Runs (resumeWith sql.toSqlBackend A.host id) d r d') :
    stateOf B sql A tables d' = stateOf B sql A tables d := by
  have hdraw : ∀ {d d' : B.State} {r : Except Store.Error String},
      B.Runs (identityWith : m String) d r d' → tables d' = tables d := by
    intro d d' r hrun
    unfold identityWith at hrun
    rcases C.runBind _ _ d r d' hrun with ⟨a, d₁, ha, hrun⟩ | ⟨e, he, -⟩
    · have h₁ := (C.drawKeeps _ _ _ ha).1
      rcases C.runBind _ _ d₁ r d' hrun with ⟨b, d₂, hb, hrun⟩ | ⟨e, he, -⟩
      · have h₂ := (C.drawKeeps _ _ _ hb).1
        rcases C.runBind _ _ d₂ r d' hrun with ⟨c, d₃, hc, hrun⟩ | ⟨e, he, -⟩
        · have h₃ := (C.drawKeeps _ _ _ hc).1
          exact ((C.pureKeeps _ _ _ _ hrun).1.trans h₃).trans (h₂.trans h₁)
        · exact ((C.drawKeeps _ _ _ he).1.trans h₂).trans h₁
      · exact (C.drawKeeps _ _ _ he).1.trans h₁
    · exact (C.drawKeeps _ _ _ he).1
  have hview : B.view d' = B.view d :=
    (C.toSqlContract.sound A.host).resume id d r d' hrun
  unfold resumeWith at hrun
  refine stateOf_eq hview ?_
  rcases C.runBind _ _ d r d' hrun with ⟨x, d₁, hx, hrun⟩ | ⟨e, he, -⟩
  · exact (C.snapshotKeeps _ _ _ _ hrun).trans (hdraw hx)
  · exact hdraw he

end ProtocolSqlContract

end Savi.ProtocolStore
