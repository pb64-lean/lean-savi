import Savi.StoreSoundness
import Test.ProtocolEmulator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

/-!
Kernel-checked witnesses for the certified bounds on the trace an actor
executes over the emulator of the protocol's checked queries, under the
product of uniform laws on an infinite tape of tickets. The database starts
with one funded assigned study registered and one unit offered, its store
and journal those the in-memory runner certifies. With probability one half
the actor requests enrollment: the request commits the raw ticket at the
number of tickets drawn, the source releases the unit, delivers its outcome
in the assigned arm and settles the prefix, and the actor submits verdicts.
The candidate arm returns a certified rejection receipt and the baseline arm
continues. With probability one half intake stops before the request and a
latent padding draw completes the assignment sequence. Each move is computed
by the forward lemmas of the emulator. The hypotheses of the bounds are
discharged from the contract of the queries, which the emulator meets.
-/

open Savi Savi.Protocol Savi.ProtocolStore MeasureTheory ProbabilityTheory

namespace ProtocolStoreSoundnessTest

private def b : ErrorBudget := ⟨⟨"fund"⟩, 1 / 2⟩
private def unit : UnitId := ⟨"x"⟩
private def data : EnrollmentData := ⟨[]⟩
private def zero : Ticket := ⟨0, by decide⟩

private def authority : Authority Unit where
  host := {
    valuation := {
      digest := ⟨⟨Array.replicate 32 1⟩, by simp [ByteArray.size]⟩
      value := fun _ => 1
      excludeAtEnrollment := fun _ => none
      excludeByBaseline := fun _ => none }
    stakeRule := none }
  noBaselineExclusions := fun _ => rfl

-- Both potential scores are one. At half allocation the two arms give different evidence,
-- although the sharp null holds on every tape.
private def spec : StudySpec where
  design := .assigned
  bound := 1
  margin := 0
  alpha := 1 / 2
  minAdmitted := 1
  maxAdmitted := 2
  stakes := .constantGrid [0]
  selection := .all
  allocation := some (.fixed (1 / 2))
  exclusions := []
  conditions := []
  scoreDigest := authority.host.valuation.digest
  budgetAccount := some b.id

private def study : StudyId := StudyId.ofTickets zero zero zero
private def studyId {Ω : Type} : Ω → StudyId := fun _ => study

section Rows

open Savi.Store SaviDb.Queries ProtocolEmulator
open Emulator (Stored)

/-! The rows of the database through one enrollment, its delivery and its settlement. -/

private abbrev Database := Db OutcomeCodec.unit

private def entry (t : Ticket) (a : Arm) : Enrollment := ⟨0, unit, t, true, some a, some (1 / 2)⟩
private def record : AllocationRecord := ⟨⟨unit, data⟩, 0, 0, 0⟩
private def scored : Score := ⟨unit, none, 1, false⟩
private def admitted : Admission := ⟨0, unit⟩

-- The registered study with the unit offered.
private structure Offered (i : StudyId) where
  study : Holding studyOfRow (Study.registered i spec)
  budgets : List (Stored SelectBudget.Row ErrorBudget Emulator.budgetOfRow)
  charges : List (Stored SelectAccountCharges.Row ErrorBudgetCharge Emulator.chargeOfRow)
  info : Holding metaOfRow (i, 0, false)
  registration : Holding commitmentOfRow (0, i, .registration 0)
  offer : Holding offerOfRow (0, (⟨unit, data⟩ : Offer))

private def Offered.db {i : StudyId} (x : Offered i) (n : Nat) : Database where
  rt := {
    studies := [x.study.stored]
    enrollments := []
    scores := []
    admissions := []
    exclusions := []
    evaluations := []
    components := []
    verdicts := []
    budgets := x.budgets
    charges := x.charges
    drawn := 0 }
  offers := [x.offer.stored]
  releases := []
  studies := [x.info.stored]
  allocations := []
  commitments := [x.registration.stored]
  deliveries := []
  drawn := n

-- The rows of the store a load of the study reads.
private def rows (i : StudyId) (es : List Enrollment) (ss : List Score) (as : List Admission) :
    Store :=
  ⟨[Study.registered i spec], es.map (i, ·), ss.map (i, ·), as.map (i, ·), [], [], [], []⟩

private theorem Offered.load {i : StudyId} (x : Offered i) (readOnly : Bool) (raw : Nat → Ticket)
    (n : Nat) :
    loadLockedWith runtime i readOnly raw (x.db n) = (.ok (i, rows i [] [] []), x.db n) :=
  loadLockedWith_fresh (d := x.db n) (i := i.value) readOnly raw (find?_study x.study.stored) rfl
    rfl

private theorem study_rows (i : StudyId) (es : List Enrollment) (ss : List Score)
    (as : List Admission) : (rows i es ss as).study i = some (Study.registered i spec) := by
  simp [rows, Store.study, Study.registered]

private theorem propensity_half : propensity spec 1 = 1 / 2 := by decide +kernel

private theorem enroll_rows (i : StudyId) (t : Ticket) :
    (rows i [] [] []).enroll authority.host i unit data t =
      .ok (entry t (armOf (1 / 2) t), rows i [entry t (armOf (1 / 2) t)] [] []) := by
  rw [Store.enroll, study_rows]
  have digest : ¬authority.host.valuation.digest ≠ (Study.registered i spec).scoreDigest :=
    fun h => h rfl
  simp only [digest, ↓reduceIte]
  unfold entry
  rw [← propensity_half]
  rfl

-- The study with the unit enrolled under a ticket in an arm.
private structure Enrolled (i : StudyId) (t : Ticket) (a : Arm) extends Offered i where
  enrollment : Holding enrollmentOfRow (entry t a)
  allocation : Holding allocationOfRow (i, 0, record)
  commitment : Holding commitmentOfRow (1, i, .allocation record)

private def Enrolled.db {i : StudyId} {t : Ticket} {a : Arm} (x : Enrolled i t a) (n : Nat) :
    Database :=
  { x.toOffered.db n with
    rt := { (x.toOffered.db n).rt with enrollments := [(i.value, x.enrollment.stored)] }
    allocations := [x.allocation.stored]
    commitments := [x.registration.stored, x.commitment.stored] }

private theorem Offered.info_eq {i : StudyId} (x : Offered i) (n : Nat) :
    (x.db n).tables.journal.meta i = some ⟨0, false, []⟩ := by
  simp [Offered.db, Db.tables, Tables.journal, Emulator.ordered, Emulator.place]

private theorem Offered.enroll {i : StudyId} (x : Offered i) (raw : Nat → Ticket) (n : Nat) :
    ∃ y : Enrolled i (raw n) (armOf (1 / 2) (raw n)), y.toOffered = x ∧
      runMoveWith backend authority OutcomeCodec.unit
        (.actor (.requestEnrollment i unit 0 data)) raw (x.db n) =
          (.ok (.enrolled (entry (raw n) (armOf (1 / 2) (raw n)))), y.db (n + 1)) := by
  obtain ⟨en, hen⟩ := writeEnrollmentWith_apply i (e := entry (raw n) (armOf (1 / 2) (raw n))) raw
    (x.db (n + 1)) (show (0 : Nat) < 2 ^ 63 by decide) (fun q hq => by cases hq; decide +kernel)
  obtain ⟨al, cm, hal⟩ := writeAllocationWith_apply raw
    ({ x.db (n + 1) with rt := { (x.db (n + 1)).rt with
      enrollments := (x.db (n + 1)).rt.enrollments ++ [(i.value, en.stored)] } } : Database)
    i record (k := 0) (n := 1) (o := x.offer.stored) rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl (by simp [Offered.db]) rfl
  refine ⟨⟨x, en, al, cm⟩, rfl, ?_⟩
  exact runMove_requestEnrollment (s := Study.registered i spec) (info := ⟨0, false, []⟩)
    (st := rows i [] [] []) (st' := rows i [entry (raw n) (armOf (1 / 2) (raw n))] [] []) rfl
    (fun m => x.load false raw m) (study_rows i [] [] []) (x.info_eq n)
    ⟨rfl, Nat.le_refl _, rfl, fun _ h => absurd h List.not_mem_nil, List.not_mem_nil⟩
    (enroll_rows i (raw n))
    (writeWith_apply rfl rfl rfl (forM_one_apply hen) rfl rfl rfl rfl) hal

/-! The rows of the study in the store a load reads. -/

private theorem rowsOf_map {α : Type} (i : StudyId) (l : List α) :
    Store.rowsOf (l.map (i, ·)) i = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : Store.rowsOf ((x :: l).map (i, ·)) i = x :: Store.rowsOf (l.map (i, ·)) i := by
      simp [Store.rowsOf]
    rw [h, ih]

private theorem enrollments_rows (i : StudyId) (es : List Enrollment) (ss : List Score)
    (as : List Admission) : (rows i es ss as).enrollments i = es := rowsOf_map i es

private theorem scores_rows (i : StudyId) (es : List Enrollment) (ss : List Score)
    (as : List Admission) : (rows i es ss as).studyScores i = ss := rowsOf_map i ss

private theorem admissions_rows (i : StudyId) (es : List Enrollment) (ss : List Score)
    (as : List Admission) : (rows i es ss as).admissions i = as := rowsOf_map i as

private theorem enrollment_rows (i : StudyId) (t : Ticket) (a : Arm) (ss : List Score)
    (as : List Admission) : (rows i [entry t a] ss as).enrollment i unit = some (entry t a) := by
  rw [Store.enrollment, enrollments_rows]
  rfl

private theorem load_rows {i : StudyId} (d : Database)
    (s : Holding studyOfRow (Study.registered i spec)) (es : List Enrollment) (ss : List Score)
    (as : List Admission) (hstudies : d.rt.studies = [s.stored])
    (hevaluations : d.rt.evaluations = [])
    (hrows : loaded d i.value (Study.registered i spec) [] = rows i es ss as) (readOnly : Bool)
    (raw : Nat → Ticket) :
    loadLockedWith runtime i readOnly raw d = (.ok (i, rows i es ss as), d) := by
  have h := loadLockedWith_fresh (d := d) (i := i.value) (s := s.stored) readOnly raw
    (by rw [hstudies]; exact find?_study s.stored) rfl (by rw [hevaluations]; rfl)
  rw [hrows] at h
  exact h

private theorem Enrolled.load {i : StudyId} {t : Ticket} {a : Arm} (x : Enrolled i t a)
    (readOnly : Bool) (raw : Nat → Ticket) (n : Nat) :
    loadLockedWith runtime i readOnly raw (x.db n) = (.ok (i, rows i [entry t a] [] []), x.db n) :=
  load_rows _ x.study _ _ _ rfl rfl
    (by simp [loaded, Enrolled.db, Offered.db, rows, Store.initial, Emulator.ordered,
      Emulator.place, Study.registered]) readOnly raw

private theorem Enrolled.roster {i : StudyId} {t : Ticket} {a : Arm} (x : Enrolled i t a)
    (n : Nat) : committedEnrollments (x.db n).rt.view i = [entry t a] := by
  simp [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions, Store.rowsOf,
    Enrolled.db, Offered.db, Emulator.Tables.view, Emulator.rebuild, Emulator.Tables.rows,
    Emulator.ordered, Emulator.place, entry]

-- The study with the unit enrolled and released.
private structure Released (i : StudyId) (t : Ticket) (a : Arm) extends Enrolled i t a where
  release : Holding releaseOfRow (0, unit)

private def Released.db {i : StudyId} {t : Ticket} {a : Arm} (x : Released i t a) (n : Nat) :
    Database :=
  { x.toEnrolled.db n with releases := [x.release.stored] }

private theorem Enrolled.release {i : StudyId} {t : Ticket} {a : Arm} (x : Enrolled i t a)
    (raw : Nat → Ticket) (n : Nat) :
    ∃ y : Released i t a, y.toEnrolled = x ∧
      runMoveWith backend authority OutcomeCodec.unit (.trusted (.release unit)) raw (x.db n) =
        (.ok .done, y.db n) := by
  obtain ⟨rl, hrl⟩ := writeReleaseWith_apply raw (x.db n) unit (n := 0) rfl (by decide) rfl rfl
  exact ⟨⟨x, rl⟩, rfl, runMove_release rfl List.not_mem_nil hrl⟩

private theorem Released.load {i : StudyId} {t : Ticket} {a : Arm} (x : Released i t a)
    (readOnly : Bool) (raw : Nat → Ticket) (n : Nat) :
    loadLockedWith runtime i readOnly raw (x.db n) = (.ok (i, rows i [entry t a] [] []), x.db n) :=
  load_rows _ x.study _ _ _ rfl rfl
    (by simp [loaded, Released.db, Enrolled.db, Offered.db, rows, Store.initial, Emulator.ordered,
      Emulator.place, Study.registered]) readOnly raw

private theorem score_rows (i : StudyId) (t : Ticket) (a : Arm) :
    (rows i [entry t a] [] []).score authority.host i unit none 1 =
      .ok (rows i [entry t a] [scored] []) := by
  rw [Store.score, study_rows]
  have digest : ¬authority.host.valuation.digest ≠ (Study.registered i spec).scoreDigest :=
    fun h => h rfl
  simp only [digest, ↓reduceIte, enrollment_rows]
  rfl

-- The study with the outcome of the unit delivered in its arm and scored.
private structure Finalized (i : StudyId) (t : Ticket) (a : Arm) extends Released i t a where
  score : Holding scoreOfRow scored
  delivery : Holding (deliveryOfRow OutcomeCodec.unit) (0, ⟨⟨unit, some a, ()⟩, i⟩)

private def Finalized.db {i : StudyId} {t : Ticket} {a : Arm} (x : Finalized i t a) (n : Nat) :
    Database :=
  { x.toReleased.db n with
    rt := { (x.toReleased.db n).rt with scores := [(i.value, x.score.stored)] }
    deliveries := [x.delivery.stored] }

private theorem Released.finalize {i : StudyId} {t : Ticket} {a : Arm} (x : Released i t a)
    (raw : Nat → Ticket) (n : Nat) :
    ∃ y : Finalized i t a, y.toReleased = x ∧
      runMoveWith backend authority OutcomeCodec.unit
        (.trusted (.finalizeOutcome i unit (some a) ())) raw (x.db n) = (.ok .done, y.db n) := by
  obtain ⟨sc, hsc⟩ := writeScoreWith_apply i (x := scored) raw (x.db n) (by decide +kernel)
  obtain ⟨dl, hdl⟩ := writeDeliveryWith_apply raw
    ({ x.db n with rt := { (x.db n).rt with
      scores := (x.db n).rt.scores ++ [(i.value, sc.stored)] } } : Database)
    ⟨⟨unit, some a, ()⟩, i⟩ (n := 0) rfl (by decide) rfl rfl
    (by simp [Released.db, Enrolled.db, Offered.db, Study.registered])
  refine ⟨⟨x, sc, dl⟩, rfl, ?_⟩
  exact runMove_finalizeOutcome (s := Study.registered i spec) (e := entry t a)
    (st := rows i [entry t a] [] []) (st' := rows i [entry t a] [scored] []) rfl
    (x.load false raw n) (study_rows i _ _ _) (enrollment_rows i t a _ _) List.mem_cons_self
    (by cases a <;> rfl) rfl (score_rows i t a)
    (writeWith_apply rfl rfl rfl rfl (forM_one_apply hsc) rfl rfl rfl) hdl

private theorem Finalized.load {i : StudyId} {t : Ticket} {a : Arm} (x : Finalized i t a)
    (readOnly : Bool) (raw : Nat → Ticket) (n : Nat) :
    loadLockedWith runtime i readOnly raw (x.db n) =
      (.ok (i, rows i [entry t a] [scored] []), x.db n) :=
  load_rows _ x.study _ _ _ rfl rfl
    (by simp [loaded, Finalized.db, Released.db, Enrolled.db, Offered.db, rows, Store.initial,
      Emulator.ordered, Emulator.place, Study.registered]) readOnly raw

private theorem ready_rows (i : StudyId) (t : Ticket) (a : Arm) :
    readyPrefix (rows i [entry t a] [scored] []) (Study.registered i spec) = [entry t a] := by
  simp only [readyPrefix, pendingCommitted, committedEnrollments, available, Store.scores,
    Study.registered, enrollments_rows, scores_rows]
  rfl

private theorem admit_rows (i : StudyId) (t : Ticket) (a : Arm) :
    (rows i [entry t a] [scored] []).admit authority.host i unit =
      .ok (none, rows i [entry t a] [scored] [admitted]) := by
  rw [Store.admit, study_rows]
  have digest : ¬authority.host.valuation.digest ≠ (Study.registered i spec).scoreDigest :=
    fun h => h rfl
  simp only [digest, ↓reduceIte, enrollment_rows, Store.scores, scores_rows]
  rfl

-- The study with the unit admitted.
private structure Settled (i : StudyId) (t : Ticket) (a : Arm) extends Finalized i t a where
  admission : Holding admissionOfRow admitted

private def Settled.db {i : StudyId} {t : Ticket} {a : Arm} (x : Settled i t a) (n : Nat) :
    Database :=
  { x.toFinalized.db n with
    rt := { (x.toFinalized.db n).rt with admissions := [(i.value, x.admission.stored)] } }

private theorem Finalized.settle {i : StudyId} {t : Ticket} {a : Arm} (x : Finalized i t a)
    (raw : Nat → Ticket) (n : Nat) :
    ∃ y : Settled i t a, y.toFinalized = x ∧
      runMoveWith backend authority OutcomeCodec.unit (.trusted (.settlePrefix i)) raw (x.db n) =
        (.ok .done, y.db n) := by
  obtain ⟨ad, had⟩ := writeAdmissionWith_apply i (x := admitted) raw (x.db n)
    (show (0 : Nat) < 2 ^ 63 by decide)
  refine ⟨⟨x, ad⟩, rfl, ?_⟩
  refine runMove_settlePrefix (s := Study.registered i spec)
    (st := rows i [entry t a] [scored] []) rfl (x.load false raw n) (study_rows i _ _ _) ?_
  rw [ready_rows]
  exact forM_one_apply (settleWith_apply (e := entry t a) (x.load false raw n) (admit_rows i t a)
    (writeWith_apply rfl rfl rfl rfl rfl (forM_one_apply had) rfl rfl))

private theorem Settled.load {i : StudyId} {t : Ticket} {a : Arm} (x : Settled i t a)
    (readOnly : Bool) (raw : Nat → Ticket) (n : Nat) :
    loadLockedWith runtime i readOnly raw (x.db n) =
      (.ok (i, rows i [entry t a] [scored] [admitted]), x.db n) :=
  load_rows _ x.study _ _ _ rfl rfl
    (by simp [loaded, Settled.db, Finalized.db, Released.db, Enrolled.db, Offered.db, rows,
      Store.initial, Emulator.ordered, Emulator.place, Study.registered]) readOnly raw

private theorem inputs_rows (i : StudyId) (t : Ticket) (a : Arm) :
    inputs (rows i [entry t a] [scored] [admitted]) (Study.registered i spec) =
      [.assigned a (1 / 2) 1] := by
  simp only [inputs, Study.registered, admissions_rows, acceptedPrefix, List.foldl_cons,
    List.foldl_nil, insertByPosition, List.filterMap_cons, List.filterMap_nil, admitted,
    enrollment_rows, Store.scores, scores_rows]
  rfl

private def evaluation (v : EvaluationId) (a : Arm) (w : Rat) (decision : Decision) : Evaluation :=
  ⟨v, 1, digest [.assigned a (1 / 2) 1], [w], w, [], decision, runtimeDigest⟩

private def evaluated (i : StudyId) (t : Ticket) (a : Arm) (s : Study) (e : Evaluation) : Store :=
  ⟨[s], [(i, entry t a)], [(i, scored)], [(i, admitted)], [], [(i, e)], [], []⟩

private theorem evaluate_rows (i : StudyId) (t : Ticket) (a : Arm) (v : EvaluationId) {w : Rat}
    {decision : Decision}
    (hw : spec.wealthFrom spec.stakes.rules none [.assigned a (1 / 2) 1] = [w])
    (he : evidenceOf [w] = w) (hd : spec.decide 1 w [] = decision) :
    (rows i [entry t a] [scored] [admitted]).evaluate authority.host i (sortVerdicts []) v =
      .ok (evaluation v a w decision,
        if decision = .continue then
          evaluated i t a (Study.registered i spec) (evaluation v a w decision)
        else
          evaluated i t a
            { Study.registered i spec with status := .terminal, terminalEvaluation := some v }
            (evaluation v a w decision)) := by
  rw [Store.evaluate, study_rows]
  have hrules : authority.host.rules? (Study.registered i spec).specification =
      some spec.stakes.rules := rfl
  have hsort : sortVerdicts [] = [] := by simp [sortVerdicts]
  have hmatch : verdictsMatch (Study.registered i spec).specification.conditions [] = true := rfl
  have hnew : (rows i [entry t a] [scored] [admitted]).evaluation v = none := rfl
  have hnone : (rows i [entry t a] [scored] [admitted]).evaluations i = [] := rfl
  have hlatest : (rows i [entry t a] [scored] [admitted]).latestEvaluation
      (Study.registered i spec).id = none := rfl
  have hwealth : (Study.registered i spec).specification.wealthFrom spec.stakes.rules none
      [.assigned a (1 / 2) 1] = [w] := hw
  have hdecision : (rows i [entry t a] [scored] [admitted]).decisionOf (Study.registered i spec)
      1 w [] = decision := hd
  have hterminal : (Study.registered i spec).terminalEvaluation = none := rfl
  simp only [hrules, hsort, inputs_rows, hmatch, hnew, hnone, hlatest, hwealth, he,
    List.length_singleton, hdecision, hterminal]
  by_cases hc : decision = .continue
  · simp only [hc, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    rfl
  · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Store.markTerminal]
    have hid : (Study.registered i spec).id = i := rfl
    simp only [rows, List.map_cons, List.map_nil, hid, ↓reduceIte]
    rfl

private theorem wealth_candidate :
    spec.wealthFrom spec.stakes.rules none [.assigned .candidate (1 / 2) 1] = [2] := by
  decide +kernel

private theorem wealth_baseline :
    spec.wealthFrom spec.stakes.rules none [.assigned .baseline (1 / 2) 1] = [0] := by
  decide +kernel

-- The rows an evaluation of one component stores, and the store a load reads after them.
private theorem Settled.record {i : StudyId} {t : Ticket} {a : Arm} (x : Settled i t a)
    (raw : Nat → Ticket) (n : Nat) (v : EvaluationId) {w : Rat} (decision : Decision)
    (hfits : Fits w) (hlabel : Decision.ofLabel decision.toLabel [] = decision) :
    ∃ d' : Database,
      writeEvaluationWith runtime i (evaluation v a w decision) raw (x.db n) = (.ok (), d') ∧
      d'.rt.studies = [x.study.stored] ∧
      (∀ s : Holding studyOfRow
          { Study.registered i spec with status := .terminal, terminalEvaluation := some v },
        loadLockedWith runtime i true raw { d' with rt := { d'.rt with studies := [s.stored] } } =
          (.ok (i, evaluated i t a
            { Study.registered i spec with status := .terminal, terminalEvaluation := some v }
            (evaluation v a w decision)),
            { d' with rt := { d'.rt with studies := [s.stored] } })) ∧
      loadLockedWith runtime i true raw d' =
        (.ok (i, evaluated i t a (Study.registered i spec) (evaluation v a w decision)), d') := by
  obtain ⟨h, cs, hid, hcs, hvalues, hall, hwrite⟩ :=
    writeEvaluationWith_apply (id := i) (e := evaluation v a w decision) raw (x.db n)
      (show (1 : Nat) < 2 ^ 63 by decide) hfits (show (1 : Nat) ≤ 2 ^ 31 by decide)
      (fun q hq => by cases hq with | head => exact hfits | tail _ h => cases h) rfl rfl rfl rfl
  obtain ⟨c, rfl⟩ : ∃ c, cs = [c] := by
    have := congrArg List.length hvalues
    simp only [List.length_map, evaluation, List.length_zip, List.length_range,
      List.length_singleton, Nat.min_self] at this
    exact List.length_eq_one_iff.mp this
  refine ⟨_, hwrite, rfl, fun s => ?_, ?_⟩
  · have := loadLockedWith_evaluated (i := i.value) (e := evaluation v a w decision) (h := h)
      (cs := [c]) (d := { ({ x.db n with rt := { (x.db n).rt with
        evaluations := (x.db n).rt.evaluations ++ [(i.value, h.stored)],
        components := (x.db n).rt.components ++ [c] } } : Database) with
        rt := { (x.db n).rt with
          studies := [s.stored]
          evaluations := (x.db n).rt.evaluations ++ [(i.value, h.stored)],
          components := (x.db n).rt.components ++ [c] } }) true raw (find?_study s.stored)
      rfl rfl rfl hid hcs hall rfl rfl hlabel
    refine this.trans ?_
    congr 3
    simp [loaded, evaluated, Settled.db, Finalized.db, Released.db, Enrolled.db, Offered.db,
      Store.initial, Emulator.ordered, Emulator.place, Study.registered]
  · have := loadLockedWith_evaluated (i := i.value) (e := evaluation v a w decision) (h := h)
      (cs := [c]) (d := ({ x.db n with rt := { (x.db n).rt with
        evaluations := (x.db n).rt.evaluations ++ [(i.value, h.stored)],
        components := (x.db n).rt.components ++ [c] } } : Database)) true raw
      (find?_study x.study.stored) rfl rfl rfl hid hcs hall rfl rfl hlabel
    refine this.trans ?_
    congr 3
    simp [loaded, evaluated, Settled.db, Finalized.db, Released.db, Enrolled.db, Offered.db,
      Store.initial, Emulator.ordered, Emulator.place, Study.registered]

private def receipt (i : StudyId) (v : EvaluationId) : Receipt :=
  ⟨i, (Study.registered i spec).specificationDigest, v, 1,
    digest [.assigned .candidate (1 / 2) 1], b.id⟩

private theorem receipt_rows (i : StudyId) (t : Ticket) (v : EvaluationId) :
    issueReceipt { Study.registered i spec with status := .terminal, terminalEvaluation := some v }
      ((evaluated i t .candidate
        { Study.registered i spec with status := .terminal, terminalEvaluation := some v }
        (evaluation v .candidate 2 .rejectNull)).evaluations i) = some (receipt i v) := by
  have hrows : (evaluated i t .candidate
      { Study.registered i spec with status := .terminal, terminalEvaluation := some v }
      (evaluation v .candidate 2 .rejectNull)).evaluations i =
        [evaluation v .candidate 2 .rejectNull] := by
    simp [evaluated, Store.evaluations, Store.rowsOf]
  rw [hrows]
  simp only [issueReceipt, Study.registered, spec, evaluation, List.find?_singleton, beq_iff_eq,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, guard_true, receipt]

/-- On the baseline arm the evaluation continues and the reply carries no receipt. -/
private theorem Settled.evaluate_baseline {i : StudyId} {t : Ticket} {a : Arm} (x : Settled i t a)
    (ha : a = .baseline) (raw : Nat → Ticket) (n : Nat) :
    ∃ d' : Database,
      runMoveWith backend authority OutcomeCodec.unit (.actor (.submitVerdicts i [])) raw (x.db n) =
        (.ok (.status i .active
          (some (evaluation ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .baseline 0
            .continue)) none), d') := by
  subst ha
  obtain ⟨d', hwrite, -, -, hafter⟩ := x.record raw (n + 3)
    ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .continue (w := 0) (by decide +kernel) rfl
  refine ⟨d', ?_⟩
  exact runMove_submitVerdicts (s := Study.registered i spec) (s' := Study.registered i spec)
    (st := rows i [entry t .baseline] [scored] [admitted])
    (st' := evaluated i t .baseline (Study.registered i spec)
      (evaluation ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .baseline 0 .continue))
    rfl (fun m => x.load false raw m) (study_rows i _ _ _)
    (evaluate_rows i t .baseline _ (w := 0) (decision := .continue) wealth_baseline
      (by decide +kernel) (by decide +kernel))
    (writeWith_apply rfl rfl rfl rfl rfl rfl (forM_one_apply hwrite) rfl) hafter
    (by simp [evaluated, Store.study, Study.registered])

/-- On the candidate arm the evaluation rejects, the study becomes terminal and the reply carries
its receipt. -/
private theorem Settled.evaluate_candidate {i : StudyId} {t : Ticket} {a : Arm} (x : Settled i t a)
    (ha : a = .candidate) (raw : Nat → Ticket) (n : Nat) :
    ∃ d' : Database,
      runMoveWith backend authority OutcomeCodec.unit (.actor (.submitVerdicts i [])) raw (x.db n) =
        (.ok (.status i .terminal
          (some (evaluation ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .candidate 2
            .rejectNull))
          (some (receipt i ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩))), d') := by
  subst ha
  obtain ⟨d', hwrite, hstudies, hafter, -⟩ := x.record raw (n + 3)
    ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .rejectNull (w := 2) (by decide +kernel) rfl
  obtain ⟨r, hterminal⟩ := writeTerminalWith_apply (id := i)
    ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ raw hstudies rfl rfl rfl
  refine ⟨{ d' with rt := { d'.rt with studies := [r.stored] } }, ?_⟩
  have := runMove_submitVerdicts (A := authority) (verdicts := []) (d := x.db n)
    (s := Study.registered i spec)
    (s' := { Study.registered i spec with
      status := .terminal
      terminalEvaluation := some ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ })
    (st := rows i [entry t .candidate] [scored] [admitted])
    (st' := evaluated i t .candidate
      { Study.registered i spec with
        status := .terminal
        terminalEvaluation := some ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ }
      (evaluation ⟨uuidOfTickets (raw n) (raw (n + 1)) (raw (n + 2))⟩ .candidate 2 .rejectNull))
    rfl (fun m => x.load false raw m) (study_rows i _ _ _)
    (evaluate_rows i t .candidate _ (w := 2) (decision := .rejectNull) wealth_candidate
      (by decide +kernel) (by decide +kernel))
    (writeWith_apply rfl rfl rfl rfl rfl rfl (forM_one_apply hwrite) (forM_one_apply hterminal))
    (hafter r) (by simp [evaluated, Store.study, Study.registered])
  rw [receipt_rows] at this
  exact this

end Rows

/-! The store and the journal of the initial database, certified by the in-memory runner:
one registration and one offer on the all-zero tape. -/

private def reference : Environment authority Unit where
  budgets := [b]
  valid := by decide +kernel
  raw := fun _ _ => zero
  schedule := fun t _ _ =>
    match t with
    | 0 => .actor
    | _ => .source (.offer unit data)

private def registrar : ActorStrategy
  | [] => some (.register spec)
  | _ => none

private def charge : ErrorBudgetCharge := ⟨b.id, study, spec.alpha⟩

private def registeredStore : Store :=
  { Store.initial [b] with
    studies := [Study.registered study spec]
    errorBudgetCharges := [charge] }

private def offeredJournal : Journal Unit :=
  { Journal.register ({} : Journal Unit) study with offers := [⟨unit, data⟩] }

private theorem reference_state : (runStrategy reference registrar () 2).current.state =
    ⟨registeredStore, offeredJournal⟩ := by
  with_unfolding_all rfl

private theorem facts : Facts authority registeredStore offeredJournal := by
  have h := (runStrategy reference registrar () 2).current.facts
  rw [reference_state] at h
  exact h

/-! The emulator's database that holds the registered study and the offered unit. -/

open SaviDb.Queries in
private theorem database : ∃ x : Offered study,
    (x.db 0).rt.view = registeredStore ∧ (x.db 0).tables.journal = offeredJournal := by
  have valid : spec.Valid :=
    facts.invariant.studiesValid (Study.registered study spec) List.mem_cons_self
  obtain ⟨p, hp⟩ : ∃ p, metaParams study 0 false = .ok p := ⟨_, rfl⟩
  obtain ⟨info, -, hinfo⟩ := metaOfRow_metaParams hp
  obtain ⟨q, hq⟩ : ∃ q, commitmentParams 0 study (.registration 0) 0 = .ok q := ⟨_, rfl⟩
  obtain ⟨registration, -, hregistration⟩ := commitmentOfRow_registration hq
  obtain ⟨o, ho⟩ : ∃ o, offerParams 0 ⟨unit, data⟩ = .ok o := ⟨_, rfl⟩
  obtain ⟨offer, -, hoffer⟩ := offerOfRow_offerParams ho
  refine ⟨{
    study := ⟨_, Store.studyOfRow_registered_total study spec valid⟩
    budgets := [⟨⟨⟨(Store.budgetParams b).id, (Store.budgetParams b).boundNumerator,
      (Store.budgetParams b).boundDenominator⟩,
      (SelectBudget.specializedPred_iff_validPred _).mp trivial⟩, b,
      Store.budgetOf_budgetParams b⟩]
    charges := [⟨⟨⟨(Store.chargeParams charge).accountId, (Store.chargeParams charge).studyId,
      (Store.chargeParams charge).alphaNumerator, (Store.chargeParams charge).alphaDenominator⟩,
      (SelectAccountCharges.specializedPred_iff_validPred _).mp trivial⟩, charge,
      Store.chargeOf_chargeParams charge⟩]
    info := ⟨info, hinfo⟩
    registration := ⟨registration, hregistration⟩
    offer := ⟨offer, hoffer⟩ }, rfl, ?_⟩
  refine congrArg
    (fun f => (⟨[⟨unit, data⟩], [(study, .registration 0)], f, [], []⟩ : Journal Unit))
    (funext fun i => ?_)
  by_cases h : i = study
  · subst h
    simp [Offered.db, ProtocolEmulator.Db.tables, Emulator.ordered, Emulator.place,
      Journal.register, Journal.setMeta, Journal.sourceCursor]
  · have h' : ¬study = i := fun e => h e.symm
    simp [Offered.db, ProtocolEmulator.Db.tables, Emulator.ordered, Emulator.place,
      Journal.register, Journal.setMeta, h, h']

/-! The law of the tape: a countable product of discrete uniform laws. Even coordinates
drive the database. Odd coordinates provide independent latent padding. -/

noncomputable section

private def base : Offered study := Classical.choose database

private theorem base_view : (base.db 0).rt.view = registeredStore :=
  (Classical.choose_spec database).1

private theorem base_journal : (base.db 0).tables.journal = offeredJournal :=
  (Classical.choose_spec database).2

private def ticketEquiv : Ticket ≃ Fin Ticket.space where
  toFun t := ⟨t.value, t.lt⟩
  invFun i := ⟨i.val, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance : Finite Ticket := Finite.of_equiv _ ticketEquiv.symm
local instance : MeasurableSingletonClass Ticket := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def ν : Measure Ticket := uniformOn Set.univ
private instance : IsProbabilityMeasure ν :=
  isProbabilityMeasure_uniformOn (Set.finite_univ) ⟨zero, Set.mem_univ _⟩

private theorem uniform (k : ℕ) (hk : k ≤ Ticket.space) :
    ν.real {t | t.value < k} = (k : ℝ) / 2 ^ 53 := by
  let _ : Fintype Ticket := Fintype.ofEquiv _ ticketEquiv.symm
  let S : Set Ticket := {t | t.value < k}
  have eq : S.ncard = k := by
    rw [← Nat.card_fin k, ← Set.ncard_univ]
    apply Set.ncard_congr (fun t ht => (⟨t.value, ht⟩ : Fin k))
    · exact fun _ _ => Set.mem_univ _
    · intro a b _ _ he
      exact ticketEquiv.injective (Fin.ext (congrArg (Fin.val (n := k)) he))
    · intro i _
      exact ⟨⟨i.val, i.isLt.trans_le hk⟩, i.isLt, rfl⟩
  have card : Fintype.card Ticket = Ticket.space :=
    (Fintype.card_congr ticketEquiv).trans (Fintype.card_fin _)
  change (uniformOn Set.univ S).toReal = _
  rw [uniformOn_univ, card, Measure.count_apply MeasurableSpace.measurableSet_top,
    ← (Set.toFinite S).cast_ncard_eq, eq]
  norm_num [Ticket.space, ENNReal.toReal_div]

private abbrev Ω := ℕ → Ticket
private def law : Measure Ω := Measure.infinitePi (fun _ => ν)
private instance : IsProbabilityMeasure law := by unfold law; infer_instance

private def coord (k : ℕ) : Ω → Ticket := fun ω => ω k
private abbrev info (k : ℕ) := MeasurableSpace.comap (coord k) inferInstance

private theorem ambient (k : ℕ) : info k ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_pi_apply k).comap_le

private def past (time : ℕ → ℕ) (mono : Monotone time) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := ⨆ i ∈ Set.Iio (time n), info i
  mono' := fun _ _ le => iSup₂_mono' fun i hi => ⟨i, hi.trans_le (mono le), le_rfl⟩
  le' _ := iSup₂_le fun i _ => ambient i

-- The coordinates before each raw draw, and those before the ticket of each position: the
-- enrollment draws the raw ticket at 3, after the three tickets of the resumption.
private def G := past (fun k => 2 * k) (by intro i j le; dsimp; omega)
private def clock := past (fun n => 6 + 2 * n) (by intro i j le; dsimp; omega)
private def U (k : ℕ) := coord (2 * k)
private def pad (n : ℕ) := coord (6 + 2 * n + 1)

private theorem fresh (k t : ℕ) (le : t ≤ k) :
    Fresh law ν (⨆ i ∈ Set.Iio t, info i) (coord k) := by
  have iid : iIndep info law :=
    (iIndepFun_iff_iIndep _ coord law).mp
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id))
  have dis : Disjoint ({k} : Set ℕ) (Set.Iio t) := by
    simp [le]
  refine ⟨measurable_pi_apply _, (measurePreserving_eval_infinitePi (fun _ => ν) k).map_eq,
    ?_⟩
  exact indep_of_indep_of_le_left (indep_iSup_of_disjoint ambient iid dis)
    (le_iSup₂_of_le k (Set.mem_singleton k) le_rfl)

/-! The actor and the source. -/

-- Requests enrollment of the offered unit, and submits verdicts once the unit of an
-- enrollment is released.
private def actor : ActorStrategy
  | [] => some (.requestEnrollment study unit 0 data)
  | .released _ :: .result (.requestEnrollment i ..) (.ok (.enrolled _)) :: _ =>
    some (.submitVerdicts i [])
  | _ => none

-- A resumption consumes an identity. The first raw ticket determines whether intake stops
-- before the request. The source then releases the unit, delivers its outcome in the arm of
-- the ticket the request draws and settles the prefix.
private def schedule : ℕ → Ω → Transcript → Turn Unit := fun t ω history =>
  match t with
  | 0 => .resume study
  | 1 => if (U 0 ω).value < 2 ^ 52 then .actor else .source (.release unit)
  | 2 => .source (.release unit)
  | 3 => .source (.finalizeOutcome study unit (some (armOf (1 / 2) (U 3 ω))) ())
  | 4 => .source (.settlePrefix study)
  | 5 => match actor history with
    | some (.submitVerdicts ..) => .actor
    | _ => .source (.release unit)
  | _ => .source (.release unit)

private def seat (ω : Ω) (d : Database) :
    (ProtocolEmulator.storage (codec := OutcomeCodec.unit)).State :=
  ({ toDb := d, raw := fun k => U k ω } : ProtocolEmulator.State OutcomeCodec.unit)

private def environment : SqlEnvironment ProtocolEmulator.storage
    (ProtocolEmulator.backend (codec := OutcomeCodec.unit)) authority ProtocolEmulator.tables
    ProtocolEmulator.entropy Ω where
  exec := ProtocolEmulator.run
  runs := ProtocolEmulator.run_runs
  initial := fun ω => seat ω (base.db 0)
  invariant := fun _ => by
    change Facts authority (base.db 0).rt.view (base.db 0).tables.journal
    rw [base_view, base_journal]
    exact facts
  unenrolled := fun _ i => by
    change committedEnrollments (base.db 0).rt.view i = []
    rw [base_view]
    rfl
  schedule := schedule
  raw := U
  tape := fun _ _ => rfl

private theorem seen (ω : Ω) : Study.registered study spec ∈
    (ProtocolEmulator.storage.view (environment.initial ω)).studies := by
  change _ ∈ (base.db 0).rt.view.studies
  rw [base_view]
  exact List.mem_cons_self

private theorem funded (ω : Ω) :
    b ∈ (ProtocolEmulator.storage.view (environment.initial ω)).errorBudgets := by
  change _ ∈ (base.db 0).rt.view.errorBudgets
  rw [base_view]
  exact List.mem_cons_self

private theorem meets : ProtocolSqlContract ProtocolEmulator.storage
    (ProtocolEmulator.backend (codec := OutcomeCodec.unit)) OutcomeCodec.unit
    ProtocolEmulator.tables ProtocolEmulator.entropy :=
  ProtocolEmulator.contract OutcomeCodec.unit

/-! A turn of an execution, from the run of its program: a resumption and a source event
leave the database their run leaves, and the transcript gains the release that returned. -/

section Turns

variable {Ψ : Type} {O : Type} {m : Type → Type} [Monad m] [MonadExcept Store.Error m]
  [TicketSource m] {B : Storage m Store.Error} {sql : ProtocolSqlBackend m} {A : Authority O}
  {codec : OutcomeCodec O} {tables : B.State → Tables O} {entropy : B.State → Entropy}
  (E : SqlEnvironment B sql A tables entropy Ψ) (strategy : ActorStrategy)

private theorem resume_turn {ω : Ψ} {t : ℕ} {i : StudyId}
    (turn : E.schedule t ω (runSqlStrategy E codec strategy ω t).history = .resume i) :
    runSqlStrategy E codec strategy ω (t + 1) =
      ⟨(E.exec (Store.resumeWith sql.toSqlBackend A.host i)
        (runSqlStrategy E codec strategy ω t).state).2,
        (runSqlStrategy E codec strategy ω t).history⟩ := by
  rw [runSqlStrategy]
  simp only [turn]
  rfl

private theorem source_state {ω : Ψ} {t : ℕ} {a : TrustedMove O}
    (turn : E.schedule t ω (runSqlStrategy E codec strategy ω t).history = .source a) :
    (runSqlStrategy E codec strategy ω (t + 1)).state =
      (E.exec (runMoveWith sql A codec (.trusted a))
        (runSqlStrategy E codec strategy ω t).state).2 := by
  rw [runSqlStrategy]
  simp only [turn]
  rfl

private theorem release_history {ω : Ψ} {t : ℕ} {u : UnitId} {r : Reply}
    (turn : E.schedule t ω (runSqlStrategy E codec strategy ω t).history = .source (.release u))
    (ok : (E.exec (runMoveWith sql A codec (.trusted (.release u)))
      (runSqlStrategy E codec strategy ω t).state).1 = .ok r) :
    (runSqlStrategy E codec strategy ω (t + 1)).history =
      .released u :: (runSqlStrategy E codec strategy ω t).history := by
  rw [runSqlStrategy]
  simp only [turn]
  conv_lhs => whnf
  rw [ok]

private theorem quiet_history {ω : Ψ} {t : ℕ} {a : TrustedMove O}
    (turn : E.schedule t ω (runSqlStrategy E codec strategy ω t).history = .source a)
    (offer : ∀ u x, a ≠ .offer u x) (release : ∀ u, a ≠ .release u) :
    (runSqlStrategy E codec strategy ω (t + 1)).history =
      (runSqlStrategy E codec strategy ω t).history := by
  rw [runSqlStrategy]
  simp only [turn]
  conv_lhs => whnf
  split
  · rename_i h _
    cases h
  · rename_i h _
    cases h
  · rename_i h _
    exact absurd (Move.trusted.inj h) (offer _ _)
  · rename_i h _
    exact absurd (Move.trusted.inj h) (release _)
  · rfl

end Turns

/-! The execution: the databases and the transcripts on the paths where intake continues. -/

private abbrev world (ω : Ω) (t : ℕ) := runSqlStrategy environment OutcomeCodec.unit actor ω t
private abbrev path := execSqlTrace environment OutcomeCodec.unit actor

private theorem exec_seat {α : Type} {x : ProtocolEmulator.Emu OutcomeCodec.unit α} {ω : Ω}
    {d d' : Database} {r : Except Store.Error α} (h : x (fun k => U k ω) d = (r, d')) :
    environment.exec x (seat ω d) = (r, seat ω d') := by
  show ((x (fun k => U k ω) d).1, ({ toDb := (x (fun k => U k ω) d).2, raw := fun k => U k ω } :
    ProtocolEmulator.State OutcomeCodec.unit)) = _
  rw [h]
  rfl

private theorem source_step {ω : Ω} {t : ℕ} {a : TrustedMove Unit} {d d' : Database}
    {r : Reply} (turn : environment.schedule t ω (world ω t).history = .source a)
    (state : (world ω t).state = seat ω d)
    (run : runMoveWith ProtocolEmulator.backend authority OutcomeCodec.unit (.trusted a)
      (fun k => U k ω) d = (.ok r, d')) :
    (world ω (t + 1)).state = seat ω d' := by
  refine (source_state environment actor turn).trans ?_
  rw [state, exec_seat run]

-- The resumption draws the three tickets of an identity.
private theorem resumed (ω : Ω) :
    (world ω 1).state = seat ω (base.db 3) ∧ (world ω 1).history = [] := by
  have turn : environment.schedule 0 ω (world ω 0).history = .resume study := rfl
  have run := ProtocolEmulator.resumeWith_apply (host := authority.host) (id := study)
    (fun k => U k ω) (base.db 0) (base.load true _ 3)
  have step : world ω 1 = _ := resume_turn environment actor turn
  rw [step]
  exact ⟨congrArg (seat ω) run, rfl⟩

private def row (ω : Ω) : Enrollment := entry (U 3 ω) (armOf (1 / 2) (U 3 ω))

private abbrev request : ActorMove := .requestEnrollment study unit 0 data

-- The request enrolls the unit under the raw ticket at 3.
private theorem enrolled (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52) :
    ∃ y : Enrolled study (U 3 ω) (armOf (1 / 2) (U 3 ω)),
      (world ω 2).state = seat ω (y.db 4) ∧
      (world ω 2).history = [.result request (.ok (.enrolled (row ω)))] := by
  obtain ⟨state, history⟩ := resumed ω
  obtain ⟨y, -, run⟩ := base.enroll (fun k => U k ω) 3
  have turn : environment.schedule 1 ω (world ω 1).history =
      if (U 0 ω).value < 2 ^ 52 then .actor else .source (.release unit) := rfl
  rw [ite_eq_left yes] at turn
  have act : actor (world ω 1).history = some request := by
    rw [history]
    rfl
  obtain ⟨-, next, seen⟩ := runSqlStrategy_actor_call meets environment actor turn act
    (reply := .enrolled (row ω)) (by rw [state]; exact congrArg Prod.fst (exec_seat run))
  exact ⟨y, next.trans (by rw [state]; exact congrArg Prod.snd (exec_seat run)),
    seen.trans (by rw [history])⟩

-- The source releases the unit, delivers its outcome in the assigned arm and settles.
private theorem settled (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52) :
    ∃ s : Settled study (U 3 ω) (armOf (1 / 2) (U 3 ω)),
      (world ω 5).state = seat ω (s.db 4) ∧
      (world ω 5).history = [.released unit, .result request (.ok (.enrolled (row ω)))] := by
  obtain ⟨y, state₂, history₂⟩ := enrolled ω yes
  obtain ⟨z, -, release⟩ := y.release (fun k => U k ω) 4
  have turn₂ : environment.schedule 2 ω (world ω 2).history = .source (.release unit) := rfl
  have state₃ : (world ω 3).state = _ := source_step turn₂ state₂ release
  have history₃ : (world ω 3).history = _ := release_history environment actor turn₂ (r := .done)
    (by rw [state₂]; exact congrArg Prod.fst (exec_seat release))
  obtain ⟨f, -, finalize⟩ := z.finalize (fun k => U k ω) 4
  have turn₃ : environment.schedule 3 ω (world ω 3).history =
      .source (.finalizeOutcome study unit (some (armOf (1 / 2) (U 3 ω))) ()) := rfl
  have state₄ : (world ω 4).state = _ := source_step turn₃ state₃ finalize
  have history₄ : (world ω 4).history = _ := quiet_history environment actor turn₃
    (fun _ _ h => nomatch h) (fun _ h => nomatch h)
  obtain ⟨s, -, settle⟩ := f.settle (fun k => U k ω) 4
  have turn₄ : environment.schedule 4 ω (world ω 4).history = .source (.settlePrefix study) :=
    rfl
  have state₅ : (world ω 5).state = _ := source_step turn₄ state₄ settle
  have history₅ : (world ω 5).history = _ := quiet_history environment actor turn₄
    (fun _ _ h => nomatch h) (fun _ h => nomatch h)
  exact ⟨s, state₅, by rw [history₅, history₄, history₃, history₂]⟩

private theorem submits (ω : Ω) (history : Transcript) :
    environment.schedule 5 ω history =
      match actor history with
      | some (.submitVerdicts ..) => .actor
      | _ => .source (.release unit) :=
  rfl

private def evaluationId (ω : Ω) : EvaluationId := ⟨uuidOfTickets (U 4 ω) (U 5 ω) (U 6 ω)⟩

/-- Where intake continues and the ticket of the request assigns the candidate arm, the
actor's verdicts return a rejection receipt of the study. -/
private theorem rejected (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52)
    (candidate : armOf (1 / 2) (U 3 ω) = .candidate) :
    (world ω 6).history = .result (.submitVerdicts study [])
      (.ok (.status study .terminal (some (evaluation (evaluationId ω) .candidate 2 .rejectNull))
        (some (receipt study (evaluationId ω))))) :: (world ω 5).history := by
  obtain ⟨s, state, history⟩ := settled ω yes
  obtain ⟨d', run⟩ := s.evaluate_candidate candidate (fun k => U k ω) 4
  have act : actor (world ω 5).history = some (.submitVerdicts study []) := by
    rw [history]
    rfl
  have turn : environment.schedule 5 ω (world ω 5).history = .actor := by
    rw [submits, act]
  exact (runSqlStrategy_actor_call meets environment actor turn act
    (by rw [state]; exact congrArg Prod.fst (exec_seat run))).2.2

/-- Where intake continues and the ticket of the request assigns the baseline arm, the
evaluation of the actor's verdicts continues and the reply carries no receipt. -/
private theorem continued (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52)
    (baseline : armOf (1 / 2) (U 3 ω) = .baseline) :
    (world ω 6).history = .result (.submitVerdicts study [])
      (.ok (.status study .active (some (evaluation (evaluationId ω) .baseline 0 .continue))
        none)) :: (world ω 5).history := by
  obtain ⟨s, state, history⟩ := settled ω yes
  obtain ⟨d', run⟩ := s.evaluate_baseline baseline (fun k => U k ω) 4
  have act : actor (world ω 5).history = some (.submitVerdicts study []) := by
    rw [history]
    rfl
  have turn : environment.schedule 5 ω (world ω 5).history = .actor := by
    rw [submits, act]
  exact (runSqlStrategy_actor_call meets environment actor turn act
    (by rw [state]; exact congrArg Prod.fst (exec_seat run))).2.2

/-- The receipt in the transcript puts the path in the rejection event of the study. -/
private theorem rejects (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52)
    (candidate : armOf (1 / 2) (U 3 ω) = .candidate) :
    ω ∈ protocolRejections authority path studyId := by
  refine runSqlStrategy_receipt_mem_protocolRejections meets environment actor studyId
    (ω := ω) (t := 6) (move := .submitVerdicts study []) (status := .terminal)
    (ev := some (evaluation (evaluationId ω) .candidate 2 .rejectNull))
    (c := receipt study (evaluationId ω)) ?_
  rw [rejected ω yes candidate]
  exact List.mem_cons_self

-- On the all-zero tape, intake continues and the candidate is selected.
example : (fun _ => zero) ∈ protocolRejections authority path studyId :=
  rejects _ (by decide) (by decide +kernel)

-- On a tape whose raw ticket at 3 is `2 ^ 52`, intake continues, the baseline is selected and
-- the reply to the verdicts carries no receipt.
example : ∃ e rest, (world (fun k => if k = 6 then ⟨2 ^ 52, by decide⟩ else zero) 6).history =
    .result (.submitVerdicts study []) (.ok (.status study .active (some e) none)) :: rest :=
  ⟨_, _, continued _ (by decide) (by decide +kernel)⟩

/-! The first commitment of the roster and the number of tickets drawn before it. -/

private abbrev J := sqlDrawIndex environment OutcomeCodec.unit actor studyId

private def roster (t : ℕ) (ω : Ω) := committedEnrollments (stores path t ω) (studyId ω)

private theorem roster_eq (t : ℕ) (ω : Ω) :
    roster t ω = committedEnrollments (world ω t).state.toDb.rt.view study :=
  rfl

private theorem noEarly (t : ℕ) (lt : t < 2) (ω : Ω) : roster t ω = [] := by
  interval_cases t
  · exact environment.unenrolled ω study
  · rw [roster_eq, (resumed ω).1]
    change committedEnrollments (base.db 0).rt.view study = []
    rw [base_view]
    rfl

private theorem second (ω : Ω) (yes : (U 0 ω).value < 2 ^ 52) : roster 2 ω = [row ω] := by
  obtain ⟨y, state, -⟩ := enrolled ω yes
  rw [roster_eq, state]
  exact y.roster 4

private theorem noLater (t : ℕ) (ge : 2 ≤ t) (ω : Ω) (history : Transcript)
    (turn : environment.schedule t ω history = .actor)
    {i : StudyId} {u : UnitId} {idx : ℕ} {x : EnrollmentData}
    (act : actor history = some (.requestEnrollment i u idx x)) : False := by
  simp only [environment, schedule] at turn
  split at turn <;> first | contradiction | (rw [act] at turn; contradiction)

private theorem first (n : ℕ) (ω : Ω) :
    firstCommit path studyId n ω =
      if n = 0 ∧ (U 0 ω).value < 2 ^ 52 then some 2 else none := by
  classical
  unfold firstCommit
  split
  · rename_i h
    have lt : n < (roster (Nat.find h) ω).length := Nat.find_spec h
    have mn (k : ℕ) (hk : k < Nat.find h) : (roster k ω).length ≤ n :=
      Nat.le_of_not_lt (Nat.find_min h hk)
    generalize Nat.find h = t at lt mn ⊢
    have ge : 2 ≤ t := le_of_not_gt fun hl => by
      rw [noEarly t hl] at lt
      exact Nat.not_lt_zero n lt
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨turn, ⟨u, idx, x, act⟩, -⟩ := execSqlTrace_commitment meets environment actor
      (t := k) (ω := ω) (i := studyId ω) (n := n) (mn k (Nat.lt_succ_self _)) lt
    have hk : k = 1 := by
      by_contra ne
      exact noLater k (by omega) ω _ turn act
    subst hk
    have yes : (U 0 ω).value < 2 ^ 52 := by
      by_contra no
      have stop : environment.schedule 1 ω (world ω 1).history =
          if (U 0 ω).value < 2 ^ 52 then .actor else .source (.release unit) := rfl
      rw [ite_eq_right no] at stop
      rw [stop] at turn
      cases turn
    rw [second ω yes] at lt
    rw [ite_eq_left ⟨by simpa using lt, yes⟩]
  · rename_i h
    symm
    apply ite_eq_right
    rintro ⟨rfl, yes⟩
    exact h ⟨2, show 0 < (roster 2 ω).length by rw [second ω yes]; simp⟩

private theorem draw_zero (ω : Ω) : J 0 ω = if (U 0 ω).value < 2 ^ 52 then some 3 else none := by
  change (firstCommit path studyId 0 ω).map
    (fun t => (ProtocolEmulator.entropy (world ω (t - 1)).state).drawn) = _
  rw [first]
  by_cases yes : (U 0 ω).value < 2 ^ 52
  · rw [ite_eq_left ⟨rfl, yes⟩, ite_eq_left yes, Option.map_some]
    change some (ProtocolEmulator.entropy (world ω 1).state).drawn = _
    rw [(resumed ω).1]
    rfl
  · rw [ite_eq_right fun h => yes h.2, ite_eq_right yes]
    rfl

private theorem draw_succ (n : ℕ) (ω : Ω) : J (n + 1) ω = none := by
  change (firstCommit path studyId (n + 1) ω).map
    (fun t => (ProtocolEmulator.entropy (world ω (t - 1)).state).drawn) = _
  rw [first]
  simp

private theorem allocation (n : ℕ) : allocationP path studyId n = fun _ => 1 / 2 := by
  funext ω
  rw [allocationP, committed, first]
  split
  · rename_i h
    rw [Option.bind_some]
    change ((roster 2 ω)[n]?.bind Enrollment.propensity).getD _ = _
    rw [second ω h.2, h.1]
    rfl
  · rfl

private def intake : Set Ω := {ω | (U 0 ω).value < 2 ^ 52}

private theorem visible (n : ℕ) : MeasurableSet[clock n] intake := by
  have le : info 0 ≤ clock n := le_iSup₂_of_le 0 (show 0 ∈ Set.Iio (6 + 2 * n) from
    show 0 < 6 + 2 * n by omega) le_rfl
  exact le _ (comap_measurable (coord 0)
    (MeasurableSpace.measurableSet_top (s := {t : Ticket | t.value < 2 ^ 52})))

private theorem half : law.real intake = 1 / 2 := by
  have fr : Fresh law ν (G 0) (U 0) := fresh _ _ le_rfl
  change law.real (U 0 ⁻¹' {u | u.value < 2 ^ 52}) = _
  rw [Measure.real, ← Measure.map_apply fr.1 MeasurableSpace.measurableSet_top, fr.2.1,
    ← Measure.real, uniform _ (by decide)]
  norm_num

/-- With probability one half the request commits the raw ticket at 3. -/
example : law.real {ω | J 0 ω = some 3} = 1 / 2 := by
  convert half using 2
  ext ω
  rw [Set.mem_ofPred_eq, draw_zero]
  simp [intake]

/-- With probability one half no ticket is committed: intake stops before the request. -/
example : law.real {ω | J 0 ω = none} = 1 / 2 := by
  have eq : {ω | J 0 ω = none} = intakeᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, draw_zero]
    simp [intake]
  rw [eq, measureReal_compl (clock.le 0 _ (visible 0)), probReal_univ, half]
  norm_num

/-! The hypotheses of the certified bounds on the execution. -/

private theorem trace : ProtocolTrace authority _ path :=
  execSqlTrace_protocolTrace meets environment actor

private theorem sound : (Store.sessionStorage ProtocolEmulator.storage
    (ProtocolEmulator.backend (codec := OutcomeCodec.unit)).toSqlBackend authority.host).Sound
    authority.host :=
  meets.toSqlContract.sessionSound authority.host

private def nature : Nature Ω Unit where
  response := fun _ _ _ _ => ()
  padding := fun _ _ _ => ()
  paddingTicket := pad
  exposed := fun t ω u => u ∈ (path t ω).journal.released

private theorem stable : SUTVA path studyId nature where
  release := fun _ _ _ h => h
  delivered := by
    intro t ω u a o ho
    obtain ⟨d, hd, _⟩ := Option.map_eq_some_iff.mp ho
    have eq : studyId ω = d.study ∧ u = d.unit ∧ a = d.arm := by
      simpa using List.find?_some hd
    have h := trace.facts sound t ω
    exact ⟨by rw [eq.2.1]; exact h.deliveryReleased d (List.mem_of_find?_eq_some hd),
      Subsingleton.elim _ _⟩
  stable := fun _ _ _ _ _ => rfl

private theorem scores (a : Option Arm) :
    score authority path studyId spec nature a = fun _ _ => valued authority spec () :=
  rfl

private theorem info_eq (n : ℕ) :
    pastAndScores clock (score authority path studyId spec nature (some .candidate))
      (score authority path studyId spec nature (some .baseline)) n = clock n := by
  rw [scores, scores]
  unfold pastAndScores
  rw [MeasurableSpace.comap_const, sup_bot_eq, sup_bot_eq]

private theorem draws : FreshDraws law clock J U pad
    (score authority path studyId spec nature (some .candidate))
    (score authority path studyId spec nature (some .baseline)) where
  supply := by
    refine ⟨ν, G, uniform, fun _ => fresh _ _ le_rfl, fun n => ?_, ?_⟩
    · rw [info_eq]
      exact fresh _ _ (Nat.le_succ _)
    · intro n k D hd
      rw [info_eq] at hd
      cases n with
      | succ n => simp [draw_succ]
      | zero =>
        by_cases hk : k = 3
        · subst k
          rw [show G 3 = clock 0 from rfl]
          simpa [draw_zero, intake] using hd.inter (visible 0)
        · simp [draw_zero, Ne.symm hk]
  missing := by
    intro n
    cases n with
    | zero => simpa [draw_zero, intake, Set.compl_ofPred] using (visible 0).compl
    | succ n => simp [draw_succ]
  scores := fun n => by rw [info_eq]; exact clock.le n

example : UniformTickets law clock (completedTickets J U pad)
    (score authority path studyId spec nature (some .candidate))
    (score authority path studyId spec nature (some .baseline)) :=
  thinning_uniformTickets draws

private theorem observed (n : ℕ) : Measurable[clock (n + 1)] (completedTickets J U pad n) := by
  have known (k : ℕ) (lt : k < 6 + 2 * (n + 1)) : Measurable[clock (n + 1)] (coord k) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le k (show k ∈ Set.Iio (6 + 2 * (n + 1)) from lt)
      (le_refl (info k)))
  have latent : Measurable[clock (n + 1)] (pad n) := known _ (by omega)
  cases n with
  | succ n =>
    have eq : completedTickets J U pad (n + 1) = pad (n + 1) := by
      funext ω
      rw [completedTickets, draw_succ]
    rwa [eq]
  | zero =>
    have eq : completedTickets J U pad 0 =
        fun ω => if (U 0 ω).value < 2 ^ 52 then U 3 ω else pad 0 ω := by
      funext ω
      rw [completedTickets, draw_zero]
      split_ifs <;> rfl
    rw [eq]
    exact Measurable.ite (p := fun ω => (U 0 ω).value < 2 ^ 52) (visible 1)
      (known 6 (by decide)) latent

private theorem randomization :
    Randomization law clock authority path studyId spec nature J environment.raw :=
  ⟨draws, observed, fun n => by rw [allocation]; exact measurable_const⟩

private theorem sharp : SharpNull clock authority path studyId spec nature :=
  ⟨by decide, fun _ => measurable_const, fun _ => measurable_const, fun _ _ => rfl⟩

private theorem registration : RegisteredAs path studyId spec :=
  trace.registeredAs sound fun ω => ⟨0, Study.registered study spec, seen ω, rfl, rfl⟩

/-- Over the emulator of the protocol's checked queries, the probability that the trace of
the enrolling actor ever rejects the registered assigned study is at most its level. -/
example : law (protocolRejections authority path studyId) ≤ ENNReal.ofReal spec.alpha :=
  certified_anytime_typeI_le_assigned_sharp meets environment actor registration stable
    (rules := spec.stakes.rules) rfl rfl randomization sharp

-- Restrict the null to the registration-measurable intake branch.
private def slot : Registration Unit (inferInstance : MeasurableSpace Ω) where
  id := studyId
  spec := fun _ => spec
  active := Set.univ
  truth := intake
  H := clock 0
  F := clock
  nature := nature

private theorem slot_null : slot.Null authority path law :=
  Registration.Null.of_assigned_sharp sound trace
    { indexed := fun ω _ => ⟨0, Study.registered study spec, seen ω, rfl, rfl⟩
      active := Set.subset_univ _
      initial := le_rfl
      event := visible 0
      predictable := by
        change Measurable[clock 0] (Set.univ.indicator (fun _ : Ω => (spec.alpha : ℝ)))
        simp
      fixed := fun _ _ => rfl }
    stable (rules := spec.stakes.rules) rfl rfl
    (execSqlTrace_fromTape meets environment actor studyId) randomization sharp

/-- Over the emulator of the protocol's checked queries, the expected number of false
rejections of the portfolio of the registered study is at most the bound of its account. -/
example : ∫⁻ ω, ∑' _ : Unit, (slot.truth ∩ slot.rejections authority path).indicator
    (1 : Ω → ENNReal) ω ∂law ≤ ENNReal.ofReal b.bound :=
  certified_expected_falseRejections_le meets environment actor (jobs := fun _ : Unit => slot)
    { account := funded
      distinct := fun _ _ _ _ _ _ => Subsingleton.elim _ _
      belongs := fun _ _ _ _ eq => (Option.some.inj eq).symm }
    (fun _ => slot_null)

end

-- Exercise the compiled emulator as well as kernel reduction: the registration draws the
-- identity of the study and the request the ticket at 3.
def checkAssigned (ticket : Ticket) (reject : Bool) : Bool :=
  let raw : ℕ → Ticket := fun k => if k = 3 then ticket else zero
  let run (move : Move Unit) (d : ProtocolEmulator.State OutcomeCodec.unit) :=
    ProtocolEmulator.run (runMoveWith ProtocolEmulator.backend authority OutcomeCodec.unit move) d
  match ProtocolEmulator.initial OutcomeCodec.unit [b] raw with
  | .error _ => false
  | .ok initial =>
    let moves : List (Move Unit) := [
      .actor (.register spec),
      .trusted (.offer unit data),
      .actor (.requestEnrollment study unit 0 data),
      .trusted (.release unit),
      .trusted (.finalizeOutcome study unit (some (armOf (1 / 2) ticket)) ()),
      .trusted (.settlePrefix study)]
    let d := moves.foldl (fun d move => (run move d).2) initial
    match (run (.actor (.submitVerdicts study [])) d).1 with
    | .ok (.status i _ (some e) receipt) =>
      decide (i = study) && ((e.decision == .rejectNull) == reject) && (receipt.isSome == reject)
    | _ => false

end ProtocolStoreSoundnessTest

def main : IO UInt32 := do
  unless ProtocolStoreSoundnessTest.checkAssigned ⟨0, by decide⟩ true &&
      ProtocolStoreSoundnessTest.checkAssigned ⟨2 ^ 52, by decide⟩ false do
    throw <| IO.userError "unexpected assigned decision or receipt over the emulator"
  IO.println "PASS: certified bounds over the emulator of the protocol's checked queries"
  return 0
