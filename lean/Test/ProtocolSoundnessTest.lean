import Savi.ProtocolSoundness
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

/-! Kernel-checked witnesses for executable certification and predictable thinning. -/

open Savi Savi.Protocol MeasureTheory ProbabilityTheory

namespace ProtocolSoundnessTest

private def b : ErrorBudget := ⟨⟨"fund"⟩, 1 / 2⟩
private def unit : UnitId := ⟨"x"⟩
private def data : EnrollmentData := ⟨[]⟩
private def zero : Ticket := ⟨0, by decide⟩

private def authority : Authority Unit where
  host := {
    valuation := {
      digest := ⟨⟨Array.replicate 32 0⟩, by simp [ByteArray.size]⟩
      value := fun _ => 0
      excludeAtEnrollment := fun _ => none
      excludeByBaseline := fun _ => none }
    stakeRule := none }
  noBaselineExclusions := fun _ => rfl

private def spec : StudySpec where
  design := .scored
  bound := 1
  margin := 0
  alpha := 1 / 2
  minAdmitted := 1
  maxAdmitted := 2
  stakes := .constantGrid [0]
  selection := .all
  allocation := none
  exclusions := []
  conditions := []
  scoreDigest := authority.host.valuation.digest
  budgetAccount := some b.id

-- Try an invalid second registration, then try to enroll again after exposure.
private def strategy (spec : StudySpec) : ActorStrategy
  | [] => some (.register spec)
  | [.result _ (.ok (.registered _))] => some (.register { spec with alpha := 0 })
  | .offered x :: .result _ (.error _) :: .result _ (.ok (.registered i)) :: _ =>
    some (.requestEnrollment i x.unit 0 x.data)
  | .released u :: .result (.requestEnrollment i _ idx d) _ :: _ =>
    some (.requestEnrollment i u idx d)
  | _ => none

private def study := StudyId.ofTickets zero zero zero

private def env : Environment authority Unit where
  budgets := [b]
  valid := by decide +kernel
  raw := fun _ _ => zero
  schedule := fun t _ _ =>
    match t with
    | 2 => .resume study
    | 3 => .source (.offer unit data)
    | 5 => .source (.release unit)
    | 7 => .source (.finalizeOutcome study unit none ())
    | 8 => .source (.settlePrefix study)
    | _ => .actor

private def studyId : Unit → StudyId := fun _ => study
private def scoredActor := strategy spec
private abbrev path := execTrace env scoredActor

example : ProtocolTrace authority (memory authority Tape) path :=
  execTrace_protocolTrace env scoredActor

-- Three UUIDs, including the refused call, precede one eligible enrollment.
example : (runStrategy env scoredActor () 4).cursor = 9 := by decide +kernel
example : (runStrategy env scoredActor () 7).cursor = 10 := by decide +kernel
example : (committedEnrollments (stores path 5 ()) study).length = 1 := by decide +kernel
example : ((stores path 9 ()).admissions study).length = 1 := by decide +kernel

example : drawIndex env scoredActor studyId 0 () = some 9 := by
  classical
  have h : ∃ t, 0 < (committedEnrollments (stores path t ()) (studyId ())).length :=
    ⟨5, by decide +kernel⟩
  have first : Nat.find h = 5 := by
    refine le_antisymm (Nat.find_min' h (by decide +kernel)) (le_of_not_gt fun lt => ?_)
    have mem := Nat.find_spec h
    generalize Nat.find h = n at lt mem
    interval_cases n <;> exact absurd mem (by decide +kernel)
  rw [drawIndex, firstCommit, dite_eq_left h, first]
  decide +kernel

private theorem seen (ω : Unit) : ∃ t s, s ∈ (stores path t ω).studies ∧ s.id = study ∧
    s.specification = spec :=
  ⟨1, Study.registered study spec, by with_unfolding_all exact List.mem_cons_self, rfl, rfl⟩

private def unitNature {Ω : Type} {A : Authority Unit} (E : Environment A Ω) (actor : ActorStrategy)
    (pad : ℕ → Ω → Ticket) : Nature Ω Unit where
  response := fun _ _ _ _ => ()
  padding := fun _ _ _ => ()
  paddingTicket := pad
  exposed := fun t ω u => u ∈ (execTrace E actor t ω).journal.released

private theorem unitStable {Ω : Type} {A : Authority Unit} (E : Environment A Ω) (actor : ActorStrategy)
    (id : Ω → StudyId) (pad : ℕ → Ω → Ticket) :
    SUTVA (execTrace E actor) id (unitNature E actor pad) where
  release := fun _ _ _ h => h
  delivered := by
    intro t ω u a o ho
    obtain ⟨d, hd, _⟩ := Option.map_eq_some_iff.mp ho
    have eq : id ω = d.study ∧ u = d.unit ∧ a = d.arm := by
      simpa using List.find?_some hd
    have h := (execTrace_protocolTrace E actor).facts (InMemory.sound A.host) t ω
    exact ⟨by rw [eq.2.1]; exact h.deliveryReleased d (List.mem_of_find?_eq_some hd),
      Subsingleton.elim _ _⟩
  stable := fun _ _ _ _ _ => rfl

private def noPad : ℕ → Unit → Ticket := fun _ _ => zero
private def nature := unitNature env scoredActor noPad
private theorem source : SourceModel path studyId nature :=
  (unitStable env scoredActor studyId noPad).sourceModel

private noncomputable def μ : Measure Unit := Measure.dirac ()
private instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

private def F : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℕ _ le_rfl

private theorem score_null : ScoreNull μ F spec (score authority path studyId spec nature none) := by
  change ScoreNull μ F spec (fun _ _ => 0)
  refine ⟨fun _ => measurable_const, fun n => ?_⟩
  rw [condExp_const (F.le n)]
  exact ae_of_all _ fun _ => Rat.cast_le.mpr (by decide)

example : μ (protocolRejections authority path studyId) ≤ ENNReal.ofReal spec.alpha :=
  InMemory.certified_anytime_typeI_le_score env scoredActor
    ((execTrace_protocolTrace env scoredActor).registeredAs (InMemory.sound authority.host) seen)
    source (rules := spec.stakes.rules) rfl rfl score_null

private def job : Registration Unit (inferInstance : MeasurableSpace Unit) where
  id := fun _ => study
  spec := fun _ => spec
  active := Set.univ
  truth := Set.univ
  H := inferInstance
  F := F
  nature := nature

private theorem setup : job.Setup path spec where
  indexed := fun ω _ => seen ω
  active := Set.Subset.rfl
  initial := le_rfl
  event := MeasurableSet.univ
  predictable := by
    change Measurable (Set.univ.indicator (fun _ : Unit => (spec.alpha : ℝ)))
    simp
  fixed := fun _ _ => rfl

private theorem valid : job.Null authority path μ :=
  Registration.Null.of_score (InMemory.sound authority.host) (execTrace_protocolTrace env scoredActor)
    setup source (rules := spec.stakes.rules) rfl rfl score_null

private def jobs : Unit → Registration Unit (inferInstance : MeasurableSpace Unit) := fun _ => job

private theorem funded : Portfolio path jobs b where
  account := fun _ => by with_unfolding_all exact List.mem_cons_self
  distinct := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  belongs := fun _ _ _ _ eq => (Option.some.inj eq).symm

example : ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections authority path).indicator
    (1 : Unit → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound :=
  InMemory.certified_expected_falseRejections_le env scoredActor funded (fun _ => valid)

private def pairedSpec : StudySpec := { spec with design := .paired }
private def directSpec : StudySpec := { spec with design := .direct }
private abbrev pairedPath := execTrace env (strategy pairedSpec)
private abbrev directPath := execTrace env (strategy directSpec)

private theorem pairedSeen (ω : Unit) :
    ∃ t s, s ∈ (stores pairedPath t ω).studies ∧ s.id = studyId ω ∧ s.specification = pairedSpec :=
  ⟨1, Study.registered study pairedSpec, by with_unfolding_all exact List.mem_cons_self, rfl, rfl⟩

private theorem directSeen (ω : Unit) :
    ∃ t s, s ∈ (stores directPath t ω).studies ∧ s.id = studyId ω ∧ s.specification = directSpec :=
  ⟨1, Study.registered study directSpec, by with_unfolding_all exact List.mem_cons_self, rfl, rfl⟩

private theorem pairedNull : ScoreNull μ F pairedSpec
    (difference authority pairedPath studyId pairedSpec (unitNature env (strategy pairedSpec) noPad)) := by
  have eq : difference authority pairedPath studyId pairedSpec
      (unitNature env (strategy pairedSpec) noPad) = fun _ _ => 0 := by
    funext n ω
    unfold difference
    exact sub_self _
  rw [eq]
  refine ⟨fun _ => measurable_const, fun n => ?_⟩
  rw [condExp_const (F.le n)]
  exact ae_of_all _ fun _ => Rat.cast_le.mpr (by decide)

example : μ (protocolRejections authority pairedPath studyId) ≤ ENNReal.ofReal pairedSpec.alpha :=
  InMemory.certified_anytime_typeI_le_paired env (strategy pairedSpec)
    ((execTrace_protocolTrace env _).registeredAs (InMemory.sound authority.host) pairedSeen)
    (unitStable env _ studyId noPad).sourceModel (rules := pairedSpec.stakes.rules) rfl rfl pairedNull

private theorem directNull : EFactorNull μ F (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_rfl, fun _ => ⟨0, fun _ => le_rfl⟩,
    fun _ => stronglyMeasurable_const, fun n => ?_⟩
  rw [condExp_const (F.le n)]
  exact ae_of_all _ fun _ => zero_le_one

example : μ (protocolRejections authority directPath studyId) ≤ ENNReal.ofReal directSpec.alpha :=
  InMemory.certified_anytime_typeI_le_direct (F := F) env (strategy directSpec)
    ((execTrace_protocolTrace env _).registeredAs (InMemory.sound authority.host) directSeen)
    (unitStable env _ studyId noPad).sourceModel (rules := directSpec.stakes.rules) rfl rfl
    (by
      change EFactorNull μ F (fun _ _ => ((0 : ℚ) : ℝ))
      simpa only [Rat.cast_zero] using directNull)

/-! The same draw schedule on a countable product of discrete uniform laws. Even
coordinates drive the runtime. Odd coordinates provide independent latent padding. -/

noncomputable section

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

private def G := past (fun k => 2 * k) (by intro i j le; dsimp; omega)
private def clock := past (fun n => 18 + 2 * n) (by intro i j le; dsimp; omega)
private def U (k : ℕ) := coord (2 * k)
private def pad (n : ℕ) := coord (18 + 2 * n + 1)

-- Both potential scores are one. At half allocation the two arms give
-- different evidence, although the sharp null holds on every tape.
private def positiveAuthority : Authority Unit where
  host := { authority.host with valuation := { authority.host.valuation with
    value := fun _ => 1
    digest := ⟨⟨Array.replicate 32 1⟩, by simp [ByteArray.size]⟩ } }
  noBaselineExclusions := fun _ => rfl

private def assignedSpec : StudySpec :=
  { spec with
    design := .assigned, allocation := some (.fixed (1 / 2)),
    scoreDigest := positiveAuthority.host.valuation.digest }

private def Y : ℕ → Ω → ℚ := fun _ _ => clip assignedSpec.bound 1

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

private theorem info_eq (n : ℕ) : pastAndScores clock Y Y n = clock n := by
  unfold pastAndScores Y
  rw [MeasurableSpace.comap_const, sup_bot_eq, sup_bot_eq]

-- A resumption on an empty store, a registration and a refused registration
-- consume three UUIDs. An earlier draw determines whether intake stops.
private def actor : ActorStrategy
  | .released _ :: .result (.requestEnrollment i ..) (.ok (.enrolled _)) :: _ =>
    some (.submitVerdicts i [])
  | history => strategy assignedSpec history

private def registeredId (ω : Ω) : StudyId := StudyId.ofTickets (U 3 ω) (U 4 ω) (U 5 ω)

private def assignedEnv : Environment positiveAuthority Ω where
  budgets := [b]
  valid := by decide +kernel
  raw := U
  schedule := fun t ω history =>
    match t with
    | 0 => .resume study
    | 1 | 2 => .actor
    | 3 => .source (.offer unit data)
    | 4 => if (U 0 ω).value < 2 ^ 52 then .actor else .source (.release unit)
    | 6 => .source (.finalizeOutcome (registeredId ω) unit (some (armOf (1 / 2) (U 9 ω))) ())
    | 7 => .source (.settlePrefix (registeredId ω))
    | 8 => match actor history with
      | some (.submitVerdicts ..) => .actor
      | _ => .source (.release unit)
    | _ => .source (.release unit)

private theorem cursor (ω : Ω) : (runStrategy assignedEnv actor ω 4).cursor = 9 := by
  with_unfolding_all rfl

private abbrev assignedPath := execTrace assignedEnv actor
private abbrev J := drawIndex assignedEnv actor registeredId

private theorem registered (ω : Ω) :
    ∃ t s, s ∈ (stores assignedPath t ω).studies ∧ s.id = registeredId ω ∧
      s.specification = assignedSpec :=
  ⟨2, Study.registered (registeredId ω) assignedSpec,
    by with_unfolding_all exact List.mem_cons_self, rfl, rfl⟩

private theorem registration : RegisteredAs assignedPath registeredId assignedSpec :=
  (execTrace_protocolTrace assignedEnv actor).registeredAs (InMemory.sound positiveAuthority.host) registered

private def roster (t : ℕ) (ω : Ω) :=
  committedEnrollments (stores assignedPath t ω) (registeredId ω)

private def row (ω : Ω) : Enrollment :=
  ⟨0, unit, U 9 ω, true, some (armOf (propensity assignedSpec 1) (U 9 ω)),
    some (propensity assignedSpec 1)⟩

private theorem earlyRows (t : ℕ) (lt : t < 5) (ω : Ω) :
    (stores assignedPath t ω).enrollmentRows = [] := by
  interval_cases t <;> with_unfolding_all rfl

private theorem noEarly (t : ℕ) (lt : t < 5) (ω : Ω) : roster t ω = [] := by
  simp [roster, committedEnrollments, Store.enrollments, earlyRows t lt, Store.rowsOf]

private def before (ω : Ω) := runStrategy assignedEnv actor ω 4

private def registeredStore (i : StudyId) : Store :=
  { Store.initial [b] with
    studies := [Study.registered i assignedSpec]
    errorBudgetCharges := [⟨b.id, i, assignedSpec.alpha⟩] }

private def offered (i : StudyId) : Journal Unit :=
  { (Journal.register ({} : Journal Unit) i) with offers := [⟨unit, data⟩] }

private theorem before_state (ω : Ω) :
    (before ω).current.state = ⟨registeredStore (registeredId ω), offered (registeredId ω)⟩ := by
  with_unfolding_all rfl

private def request (i : StudyId) := ActorMove.requestEnrollment i unit 0 data

private def finish (i : StudyId) (e : Enrollment) (_st : Store) :=
  (Reply.enrolled e, (offered i).allocate i { sourceStart := 0 } ⟨unit, data⟩ 0
    (inputs (registeredStore i) (Study.registered i assignedSpec)).length)

private theorem lookup (i : StudyId) :
    (registeredStore i).study i = some (Study.registered i assignedSpec) := by
  simp [registeredStore, Store.study, Study.registered]

private theorem dispatch (ω : Ω) :
    plan positiveAuthority (before ω).current.state (.actor (request (registeredId ω))) =
      .call (Runtime.enroll (registeredId ω) unit data) (finish (registeredId ω)) := by
  rw [before_state]
  generalize registeredId ω = i
  have info : (offered i).meta i = some { sourceStart := 0 } := by
    simp [offered, Journal.register, Journal.setMeta, Journal.sourceCursor]
  change actorPlan (m := InMemory Unit (StateM Tape)) (registeredStore i) (offered i) (request i) = _
  rw [request, actorPlan, lookup, info]
  rfl

private def after (ω : Ω) : Store :=
  { registeredStore (registeredId ω) with enrollmentRows := [(registeredId ω, row ω)] }

private theorem enroll (ω : Ω) :
    (registeredStore (registeredId ω)).enroll positiveAuthority.host (registeredId ω) unit data (U 9 ω) =
      .ok (row ω, after ω) := by
  unfold after
  generalize registeredId ω = i
  rw [Store.enroll, lookup]
  have digest : ¬positiveAuthority.host.valuation.digest ≠ (Study.registered i assignedSpec).scoreDigest :=
    not_not.mpr rfl
  simp only [digest, ↓reduceIte]
  rfl

private theorem enroll_run (st : Store) (i : StudyId) (raw : ℕ → Ticket) (k : ℕ) :
    ((Runtime.enroll i unit data : InMemory Unit (StateM Tape) _).run positiveAuthority.host st).run
      ⟨raw, k⟩ = (st.enroll positiveAuthority.host i unit data (raw k), ⟨raw, k + 1⟩) := by
  change ((InMemory.transition (m := StateM Tape)
    (fun host s => s.enroll host i unit data (raw k))).run positiveAuthority.host st).run
      ⟨raw, k + 1⟩ = _
  rw [InMemory.run_transition]
  rfl

private theorem enrollment_call (ω : Ω) :
    ((Runtime.enroll (registeredId ω) unit data : InMemory Unit (StateM Tape) _).run
      positiveAuthority.host (assignedPath 4 ω).backend).run
      ⟨fun k => assignedEnv.raw k ω, (runStrategy assignedEnv actor ω 4).cursor⟩ =
      (.ok (row ω, after ω), ⟨fun k => U k ω, 10⟩) := by
  change ((Runtime.enroll (registeredId ω) unit data : InMemory Unit (StateM Tape) _).run
    positiveAuthority.host (before ω).current.state.backend).run _ = _
  rw [cursor, before_state, enroll_run]
  exact congrArg (fun x => (x, (⟨fun k => U k ω, 10⟩ : Tape))) (enroll ω)

private theorem fifth (ω : Ω) : roster 5 ω =
    if (U 0 ω).value < 2 ^ 52 then [row ω] else [] := by
  have schedule : assignedEnv.schedule 4 ω (before ω).history =
      if (U 0 ω).value < 2 ^ 52 then .actor else .source (.release unit) := rfl
  split
  · rename_i yes
    rw [ite_eq_left yes] at schedule
    have act : actor (before ω).history = some (request (registeredId ω)) := by
      with_unfolding_all rfl
    have step := runStrategy_actor_call assignedEnv actor (t := 4) (ω := ω)
      schedule act (dispatch ω) (enrollment_call ω)
    change committedEnrollments (execTrace assignedEnv actor (4 + 1) ω).store (registeredId ω) = _
    rw [step.1]
    change committedEnrollments (after ω) (registeredId ω) = _
    simp [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions, Store.rowsOf,
      after, registeredStore, Store.initial, row]
  · rename_i no
    rw [ite_eq_right no] at schedule
    change assignedEnv.schedule 4 ω (runStrategy assignedEnv actor ω 4).history = _ at schedule
    refine Eq.trans ?_ (noEarly 4 (by decide) ω)
    unfold roster stores assignedPath execTrace
    rw [runStrategy, schedule]
    generalize runStrategy assignedEnv actor ω 4 = w
    rfl

private theorem noLater (t : ℕ) (ge : 5 ≤ t) (ω : Ω) (history : Transcript)
    (turn : assignedEnv.schedule t ω history = .actor)
    {i : StudyId} {u : UnitId} {idx : ℕ} {x : EnrollmentData}
    (act : actor history = some (.requestEnrollment i u idx x)) : False := by
  simp only [assignedEnv] at turn
  split at turn <;> first | contradiction | (rw [act] at turn; contradiction)

private theorem first (n : ℕ) (ω : Ω) :
    firstCommit assignedPath registeredId n ω =
      if n = 0 ∧ (U 0 ω).value < 2 ^ 52 then some 5 else none := by
  classical
  unfold firstCommit
  split
  · rename_i h
    have lt : n < (roster (Nat.find h) ω).length := Nat.find_spec h
    have mn (k : ℕ) (hk : k < Nat.find h) : (roster k ω).length ≤ n :=
      Nat.le_of_not_lt (Nat.find_min h hk)
    generalize Nat.find h = t at lt mn ⊢
    have ge : 5 ≤ t := le_of_not_gt fun hl => by
      rw [noEarly t hl] at lt
      exact Nat.not_lt_zero n lt
    have eq : t = 5 := by
      cases t with
      | zero => omega
      | succ k =>
        by_contra neq
        obtain ⟨turn, ⟨u, idx, x, act⟩, _⟩ := execTrace_commitment assignedEnv actor
          (t := k) (ω := ω) (i := registeredId ω) (n := n) (mn k (Nat.lt_succ_self _)) lt
        exact noLater k (by omega) ω _ turn act
    subst t
    rw [fifth] at lt
    split at lt
    · rename_i yes
      rw [ite_eq_left ⟨by simpa using lt, yes⟩]
    · simp at lt
  · rename_i h
    symm
    apply ite_eq_right
    rintro ⟨rfl, yes⟩
    exact h ⟨5, show 0 < (roster 5 ω).length by rw [fifth, ite_eq_left yes]; simp⟩

private theorem draw_zero (ω : Ω) : drawIndex assignedEnv actor registeredId 0 ω =
    if (U 0 ω).value < 2 ^ 52 then some 9 else none := by
  rw [drawIndex, first]
  simp [cursor]

private theorem draw_succ (n : ℕ) (ω : Ω) :
    drawIndex assignedEnv actor registeredId (n + 1) ω = none := by
  rw [drawIndex, first]
  simp

private theorem allocation (n : ℕ) : allocationP assignedPath registeredId n = fun _ => 1 / 2 := by
  funext ω
  rw [allocationP, committed, first]
  split
  · rename_i h
    rw [Option.bind_some]
    change ((roster 5 ω)[n]?.bind Enrollment.propensity).getD _ = _
    rw [fifth, ite_eq_left h.2, h.1]
    exact (show propensity assignedSpec 1 = 1 / 2 by decide +kernel)
  · rfl

-- The actor registers this identity on every path, including the stopping branch.
example : law {ω | ∃ t s, s ∈ (stores assignedPath t ω).studies ∧ s.id = registeredId ω ∧
    s.specification = assignedSpec} = 1 := by
  refine Eq.trans (congrArg law ?_) measure_univ
  exact Set.eq_univ_of_forall registered

private def intake : Set Ω := {ω | (U 0 ω).value < 2 ^ 52}

private theorem visible (n : ℕ) : MeasurableSet[clock n] intake := by
  have le : info 0 ≤ clock n := le_iSup₂_of_le 0 (show 0 ∈ Set.Iio (18 + 2 * n) from
    show 0 < 18 + 2 * n by omega) le_rfl
  exact le _ (comap_measurable (coord 0)
    (MeasurableSpace.measurableSet_top (s := {t : Ticket | t.value < 2 ^ 52})))

private theorem half : law.real intake = 1 / 2 := by
  have fr : Fresh law ν (G 0) (U 0) := fresh _ _ le_rfl
  change law.real (U 0 ⁻¹' {u | u.value < 2 ^ 52}) = _
  rw [Measure.real, ← Measure.map_apply fr.1 MeasurableSpace.measurableSet_top, fr.2.1,
    ← Measure.real, uniform _ (by decide)]
  norm_num

example : law.real {ω | J 0 ω = some 9} = 1 / 2 := by
  convert half using 2
  ext ω
  rw [Set.mem_ofPred_eq, J, draw_zero]
  simp [intake]

example : law.real {ω | J 0 ω = none} = 1 / 2 := by
  have eq : {ω | J 0 ω = none} = intakeᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, J, draw_zero]
    simp [intake]
  rw [eq, measureReal_compl (clock.le 0 _ (visible 0)), probReal_univ, half]
  norm_num

private theorem draws : FreshDraws law clock J U pad Y Y where
  supply := by
    refine ⟨ν, G, uniform, fun _ => fresh _ _ le_rfl, fun n => ?_, ?_⟩
    · rw [info_eq]
      exact fresh _ _ (Nat.le_succ _)
    · intro n k D hd
      rw [info_eq] at hd
      cases n with
      | succ n => simp [J, draw_succ]
      | zero =>
        by_cases hk : k = 9
        · subst k
          rw [show G 9 = clock 0 from rfl]
          simpa [J, draw_zero, intake] using hd.inter (visible 0)
        · simp [J, draw_zero, Ne.symm hk]
  missing := by
    intro n
    cases n with
    | zero => simpa [J, draw_zero, intake, Set.compl_ofPred] using (visible 0).compl
    | succ n => simp [J, draw_succ]
  scores := fun n => by rw [info_eq]; exact clock.le n

example : UniformTickets law clock (completedTickets J U pad) Y Y :=
  thinning_uniformTickets draws

private theorem observed (n : ℕ) : Measurable[clock (n + 1)] (completedTickets J U pad n) := by
  have known (k : ℕ) (lt : k < 18 + 2 * (n + 1)) : Measurable[clock (n + 1)] (coord k) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le k (show k ∈ Set.Iio (18 + 2 * (n + 1)) from lt)
      (le_refl (info k)))
  have latent : Measurable[clock (n + 1)] (pad n) := known _ (by omega)
  cases n with
  | succ n =>
    have eq : completedTickets J U pad (n + 1) = pad (n + 1) := by
      funext ω
      rw [completedTickets, J, draw_succ]
    rwa [eq]
  | zero =>
    have eq : completedTickets J U pad 0 = fun ω => if (U 0 ω).value < 2 ^ 52 then U 9 ω else pad 0 ω := by
      funext ω
      rw [completedTickets, J, draw_zero]
      split_ifs <;> rfl
    rw [eq]
    exact Measurable.ite (p := fun ω => (U 0 ω).value < 2 ^ 52) (visible 1) (known 18 (by decide)) latent

private def assignedNature := unitNature assignedEnv actor pad
private theorem stable : SUTVA assignedPath registeredId assignedNature :=
  unitStable assignedEnv actor registeredId pad

private theorem randomization : Randomization law clock positiveAuthority assignedPath registeredId
    assignedSpec assignedNature (drawIndex assignedEnv actor registeredId) U :=
  ⟨draws, observed, fun n => by rw [allocation]; exact measurable_const⟩

private theorem sharp : SharpNull clock positiveAuthority assignedPath registeredId assignedSpec
    assignedNature :=
  ⟨by decide, fun _ => measurable_const, fun _ => measurable_const, fun _ _ => rfl⟩

private theorem assigned : AssignedNull law clock positiveAuthority assignedPath registeredId
    assignedSpec assignedNature :=
  CounterfactualNull.of_sharpNull sharp.1 sharp.2.1 sharp.2.2.1 (fun _ _ => rfl)

example : law (protocolRejections positiveAuthority assignedPath registeredId) ≤
    ENNReal.ofReal assignedSpec.alpha :=
  InMemory.certified_anytime_typeI_le_assigned_sharp assignedEnv actor registration stable
    (rules := assignedSpec.stakes.rules) rfl rfl randomization sharp

example : law (protocolRejections positiveAuthority assignedPath registeredId) ≤
    ENNReal.ofReal assignedSpec.alpha :=
  InMemory.certified_anytime_typeI_le_assigned assignedEnv actor registration stable
    (rules := assignedSpec.stakes.rules) rfl rfl randomization assigned

-- Restrict the null to the registration-measurable intake branch.
private def slot : Registration Unit (inferInstance : MeasurableSpace Ω) where
  id := registeredId
  spec := fun _ => assignedSpec
  active := Set.univ
  truth := intake
  H := clock 0
  F := clock
  nature := assignedNature

private theorem slot_setup : slot.Setup assignedPath assignedSpec where
  indexed := fun ω _ => registered ω
  active := Set.subset_univ _
  initial := le_rfl
  event := visible 0
  predictable := by
    change Measurable[clock 0] (Set.univ.indicator (fun _ : Ω => (assignedSpec.alpha : ℝ)))
    simp
  fixed := fun _ _ => rfl

private theorem slot_null : slot.Null positiveAuthority assignedPath law :=
  Registration.Null.of_assigned_sharp (InMemory.sound positiveAuthority.host)
    (execTrace_protocolTrace assignedEnv actor) slot_setup stable
    (rules := assignedSpec.stakes.rules) rfl rfl (execTrace_fromTape assignedEnv actor registeredId)
    randomization sharp

example : law (slot.truth ∩ slot.rejections positiveAuthority assignedPath) ≤
    ∫⁻ ω in slot.truth, ENNReal.ofReal (slot.level ω) ∂law :=
  InMemory.certified_anytime_typeI_le_cond assignedEnv actor slot_null

private def portfolioJobs : Unit → Registration Unit (inferInstance : MeasurableSpace Ω) :=
  fun _ => slot

private theorem account : Portfolio assignedPath portfolioJobs b where
  account := fun _ => by with_unfolding_all exact List.mem_cons_self
  distinct := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  belongs := fun _ _ _ _ eq => (Option.some.inj eq).symm

example : ∫⁻ ω, ∑' i, ((portfolioJobs i).truth ∩
    (portfolioJobs i).rejections positiveAuthority assignedPath).indicator
      (1 : Ω → ENNReal) ω ∂law ≤ ENNReal.ofReal b.bound :=
  InMemory.certified_expected_falseRejections_le assignedEnv actor account (fun _ => slot_null)

example : law (⋃ i, (portfolioJobs i).truth ∩ (portfolioJobs i).rejections positiveAuthority assignedPath) ≤
    ENNReal.ofReal b.bound :=
  InMemory.certified_familywise_error_le assignedEnv actor account (fun _ => slot_null)

private def receiptHead : Transcript → Bool
  | .result _ (.ok (.status i _ _ (some _))) :: _ => decide (i = study)
  | _ => false

private theorem receipt_mem {history : Transcript} (ok : receiptHead history = true) :
    ∃ move status ev c, ActorObservation.result move (.ok (.status study status ev (some c))) ∈
      history := by
  unfold receiptHead at ok
  split at ok
  · rename_i move i status ev c rest
    have eq := of_decide_eq_true ok
    subst i
    exact ⟨move, status, ev, c, List.mem_cons_self⟩
  · contradiction

-- On the all-zero tape, intake continues and the candidate is selected.
example : (fun _ => zero) ∈ protocolRejections positiveAuthority assignedPath registeredId := by
  have ok : receiptHead (runStrategy assignedEnv actor (fun _ => zero) 9).history = true := by
    decide +kernel
  obtain ⟨move, status, ev, c, mem⟩ := receipt_mem ok
  exact runStrategy_receipt_mem_protocolRejections assignedEnv actor registeredId
    (ω := fun _ => zero) (t := 9) mem

end

-- Exercise the compiled runner as well as kernel reduction.
def checkHistory : Bool :=
  let w := runStrategy env scoredActor () 10
  match w.history with
  | .pass :: .result (.requestEnrollment ..) (.error _) :: .released _ ::
      .result _ (.ok (.enrolled _)) :: .offered _ :: .result _ (.error _) :: _ =>
    w.cursor == 10 && (w.current.state.store.admissions study).length == 1
  | _ => false

-- Check both decisions on a nonzero registered identity.
def checkAssigned (ticket : Ticket) (reject : Bool) : Bool :=
  let ω : Ω := fun k => if k = 0 then zero else if k = 18 then ticket else ⟨1, by decide⟩
  let w := runStrategy assignedEnv actor ω 9
  match w.history with
  | .result _ (.ok (.status i _ (some e) receipt)) :: _ =>
    decide (i = registeredId ω) && ((e.decision == .rejectNull) == reject) &&
      (receipt.isSome == reject)
  | _ => false

end ProtocolSoundnessTest

def main : IO UInt32 := do
  unless ProtocolSoundnessTest.checkHistory do
    throw <| IO.userError "unexpected certified history"
  unless ProtocolSoundnessTest.checkAssigned ⟨0, by decide⟩ true &&
      ProtocolSoundnessTest.checkAssigned ⟨2 ^ 52, by decide⟩ false do
    throw <| IO.userError "unexpected assigned decision or receipt"
  IO.println "PASS: executable protocol and probabilistic soundness"
  return 0
