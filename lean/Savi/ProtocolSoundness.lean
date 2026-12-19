import Savi.Protocol
import Savi.Soundness

/-!
# Anytime inference for the certified protocol

The actor chooses requests from a public transcript. Statistical time counts eligible
commitments, including ones whose outcomes never arrive. The raw entropy clock counts
all draws, including identifiers and draws lost on refusal. A study is identified
pathwise so that inference can follow the UUID drawn at registration.
-/

open MeasureTheory ProbabilityTheory

namespace Savi.Protocol

variable {Ω : Type*} {O : Type} {A : Authority O} {m : Type → Type} {ε : Type}
  {B : Storage m ε} {states : ℕ → Ω → ProtocolState O B} {id : Ω → StudyId}

/-- A certified starting point followed by arbitrary interleavings and stuttering. -/
def ProtocolTrace (A : Authority O) (B : Storage m ε) [Monad m] [Runtime m]
    (states : ℕ → Ω → ProtocolState O B) : Prop :=
  (∀ ω, (states 0 ω).Invariant A) ∧ ∀ t ω, states (t + 1) ω = states t ω ∨
    ∃ move r, ProtocolStep A (states t ω) move r (states (t + 1) ω)

/-- The store at each protocol time. -/
def stores (states : ℕ → Ω → ProtocolState O B) (t : ℕ) (ω : Ω) := (states t ω).store

section Trace

variable [Monad m] [Runtime m]

/-- Every state satisfies all journal, funding, order and runtime obligations. -/
theorem ProtocolTrace.facts (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (t : ℕ) (ω : Ω) : (states t ω).Invariant A := by
  induction t with
  | zero => exact h.1 ω
  | succ t ih =>
    rcases h.2 t ω with same | ⟨_, _, step⟩
    · rw [same]
      exact ih
    · exact (step.sound sound ih).1

/-- The projection is a sound runtime trace. -/
theorem ProtocolTrace.soundTrace (h : ProtocolTrace A B states) (sound : B.Sound A.host) :
    SoundTrace A.host (stores states) := fun t ω =>
  ⟨(h.facts sound t ω).invariant, (h.facts sound t ω).hostSound⟩

/-- Stored rejections and every receipt obtainable between successive states, including
read-only inspections. This also covers a status reply on a stuttering transition. -/
def protocolRejections (A : Authority O) (states : ℕ → Ω → ProtocolState O B)
    (id : Ω → StudyId) : Set Ω :=
  {ω | ω ∈ traceRejections (stores states) (id ω)} ∪
    {ω | ∃ t move status ev c, ProtocolStep A (states t ω) move
      (.status (id ω) status ev (some c)) (states (t + 1) ω)}

/-- A status receipt certifies a stored rejection at the literal requested identity. -/
theorem ProtocolTrace.protocolRejections_subset (h : ProtocolTrace A B states)
    (sound : B.Sound A.host) (id : Ω → StudyId) :
    protocolRejections A states id ⊆ {ω | ω ∈ traceRejections (stores states) (id ω)} := by
  rintro ω (stored | ⟨t, _, _, _, _, step⟩)
  · exact stored
  · exact step.receipt_traceRejections (tr := stores states) (t := t + 1) (ω := ω)
      sound (h.facts sound t ω) rfl

private theorem roster_mono (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (id : StudyId) (ω : Ω) {t u : ℕ} (le : t ≤ u) :
    committedEnrollments (stores states t ω) id <+:
      committedEnrollments (stores states u ω) id := by
  induction le with
  | refl => exact List.prefix_rfl
  | @step u _ ih =>
    refine ih.trans ?_
    rcases h.2 u ω with same | ⟨_, _, step⟩
    · unfold stores
      rw [same]
    · exact (step.sound sound (h.facts sound u ω)).2.2.1 id

end Trace

/-! ## Executable interaction -/

/-- Only public source events and the actor's own moves and replies enter its history.
Replies may concern any study. The ticket in an enrollment reply has already been drawn. -/
inductive ActorObservation
  | offered (x : Offer)
  | released (unit : UnitId)
  | result (move : ActorMove) (reply : Except Refusal Reply)
  | pass

/-- Most recent observation first. -/
abbrev Transcript := List ActorObservation

/-- An arbitrary causal policy. Returning none passes this turn, possibly forever.
Private randomness can be fixed in the closure. -/
abbrev ActorStrategy := Transcript → Option ActorMove

/-- A trusted schedule can also run a read-only runtime resumption, consuming its UUID. -/
inductive Turn (O : Type)
  | actor
  | source (move : TrustedMove O)
  | resume (id : StudyId)

/-- Entropy state private to the runner. -/
structure Tape where
  raw : ℕ → Ticket
  cursor : ℕ

instance : TicketSource (StateM Tape) where
  draw := fun s => (s.raw s.cursor, { s with cursor := s.cursor + 1 })

/-- Private runner state. Only the transcript is passed to the strategy. -/
structure Interaction (A : Authority O) where
  current : CertifiedState A Tape
  cursor : ℕ := 0
  history : Transcript := []

private def observe (move : Move O) (result : Except Refusal Reply)
    (history : Transcript) : Transcript :=
  match move, result with
  | .actor a, r => .result a r :: history
  | .trusted (.offer u data), .ok _ => .offered ⟨u, data⟩ :: history
  | .trusted (.release u), .ok _ => .released u :: history
  | _, _ => history

private def attempt (w : Interaction A) (U : ℕ → Ticket) (move : Move O) : Interaction A :=
  match (w.current.run move).run ⟨U, w.cursor⟩ with
  | (.error err, s) => ⟨w.current, s.cursor, observe move (.error err) w.history⟩
  | (.ok (r, q), s) => ⟨q, s.cursor, observe move (.ok r) w.history⟩

private def advance (w : Interaction A) (actor : ActorStrategy) (U : ℕ → Ticket) :
    Turn O → Interaction A
  | .actor =>
    match actor w.history with
    | none => { w with history := .pass :: w.history }
    | some a => attempt w U (.actor a)
  | .source a => attempt w U (.trusted a)
  | .resume i =>
    let op : InMemory O (StateM Tape) _ := Runtime.resume i
    { w with cursor := ((op.run A.host w.current.state.backend).run ⟨U, w.cursor⟩).2.cursor }

/-- The trusted environment fixes the initial accounts, source and raw tape.
The source may respond to past public requests. -/
structure Environment (A : Authority O) (Ω : Type*) where
  budgets : List ErrorBudget
  valid : (CertifiedState.initial A Tape budgets).isSome
  schedule : ℕ → Ω → Transcript → Turn O
  raw : ℕ → Ω → Ticket

/-- Execute a finite number of turns. Refused calls retain the actual advanced cursor. -/
def runStrategy (E : Environment A Ω) (actor : ActorStrategy) (ω : Ω) : ℕ → Interaction A
  | 0 => ⟨(CertifiedState.initial A Tape E.budgets).get E.valid, 0, []⟩
  | t + 1 =>
    let w := runStrategy E actor ω t
    advance w actor (fun k => E.raw k ω) (E.schedule t ω w.history)

/-- The protocol states visited by the executable strategy runner. -/
def execTrace (E : Environment A Ω) (actor : ActorStrategy) (t : ℕ) (ω : Ω) :
    MemoryState A Tape := (runStrategy E actor ω t).current.state

private theorem advances (w : Interaction A) (actor : ActorStrategy) (U : ℕ → Ticket)
    (turn : Turn O) :
    (advance w actor U turn).current = w.current ∨
    ∃ move r, ((w.current.run move).run ⟨U, w.cursor⟩).1 =
      .ok (r, (advance w actor U turn).current) ∧
      ∀ a, move = .actor a → turn = .actor ∧ actor w.history = some a := by
  cases turn <;> simp only [advance]
  · split
    · exact Or.inl rfl
    · rename_i a act
      unfold attempt
      split
      · exact Or.inl rfl
      · rename_i r q s eq
        refine Or.inr ⟨.actor a, r, congrArg Prod.fst eq, ?_⟩
        intro _ he
        cases he
        exact ⟨trivial, act⟩
  · unfold attempt
    split
    · exact Or.inl rfl
    · rename_i r q s eq
      exact Or.inr ⟨_, r, congrArg Prod.fst eq, fun _ he => nomatch he⟩
  · exact Or.inl trivial

/-- Every policy, including one that stops or repeatedly requests refused moves,
executes a certified trace. -/
theorem execTrace_protocolTrace (E : Environment A Ω) (actor : ActorStrategy) :
    ProtocolTrace A (memory A Tape) (execTrace E actor) := by
  refine ⟨fun ω => (runStrategy E actor ω 0).current.facts, ?_⟩
  intro t ω
  let w := runStrategy E actor ω t
  rcases advances w actor (fun k => E.raw k ω) (E.schedule t ω w.history) with eq | ⟨move, r, ok, _⟩
  · exact Or.inl (congrArg CertifiedState.state eq)
  · exact Or.inr ⟨move, r, run_step ok⟩

/-- A successful scheduled actor call records its reply and advances to the
returned backend, planned journal and actual post-call cursor. -/
theorem runStrategy_actor_call (E : Environment A Ω) (actor : ActorStrategy) {ω : Ω} {t : ℕ}
    {move : ActorMove} {α : Type} {op : InMemory O (StateM Tape) α}
    {finish : α → Store → Reply × Journal O} {x : α} {st : Store} {next : Tape}
    (turn : E.schedule t ω (runStrategy E actor ω t).history = .actor)
    (act : actor (runStrategy E actor ω t).history = some move)
    (dispatch : plan A (execTrace E actor t ω) (.actor move) = .call op finish)
    (ok : (op.run A.host (execTrace E actor t ω).backend).run
      ⟨fun k => E.raw k ω, (runStrategy E actor ω t).cursor⟩ = (.ok (x, st), next)) :
    execTrace E actor (t + 1) ω = ⟨st, (finish x st).2⟩ ∧
    (runStrategy E actor ω (t + 1)).cursor = next.cursor ∧
    (runStrategy E actor ω (t + 1)).history =
      .result move (.ok (finish x st).1) :: (runStrategy E actor ω t).history := by
  obtain ⟨q, run, eq⟩ := run_call (p := (runStrategy E actor ω t).current) dispatch ok
  simp only [execTrace, runStrategy, turn, advance, act, attempt, run, eq, observe, and_self]

private theorem result_in_advance (w : Interaction A) (actor : ActorStrategy)
    (U : ℕ → Ticket) (turn : Turn O) {a : ActorMove} {r : Reply}
    (mem : .result a (.ok r) ∈ (advance w actor U turn).history) :
    .result a (.ok r) ∈ w.history ∨
      ProtocolStep A w.current.state (.actor a) r (advance w actor U turn).current.state := by
  cases turn <;> simp only [advance] at mem ⊢
  · split at mem
    · exact Or.inl ((List.mem_cons.mp mem).resolve_left (by simp))
    · simp only [attempt] at mem ⊢
      split at mem
      · exact Or.inl ((List.mem_cons.mp mem).resolve_left (by simp))
      · rename_i reply q s ok
        rcases List.mem_cons.mp mem with eq | old
        · cases eq
          exact Or.inr (run_step (congrArg Prod.fst ok))
        · exact Or.inl old
  · left
    unfold attempt at mem
    split at mem <;> unfold observe at mem <;>
      split at mem <;> simp_all only [List.mem_cons, reduceCtorEq, false_or]
  · exact Or.inl mem

/-- A successful status receipt anywhere in an actor's transcript belongs to the
rejection event of its study, even after subsequent refusals or read-only turns. -/
theorem runStrategy_receipt_mem_protocolRejections (E : Environment A Ω) (actor : ActorStrategy)
    (id : Ω → StudyId) {ω : Ω} {t : ℕ} {move : ActorMove} {status : Status}
    {ev : Option Evaluation} {c : Receipt}
    (mem : .result move (.ok (.status (id ω) status ev (some c))) ∈
      (runStrategy E actor ω t).history) :
    ω ∈ protocolRejections A (execTrace E actor) id := by
  induction t with
  | zero => exact False.elim (List.not_mem_nil mem)
  | succ t ih =>
    let w := runStrategy E actor ω t
    rcases result_in_advance w actor (fun k => E.raw k ω) (E.schedule t ω w.history) mem with
      old | step
    · exact ih old
    · exact Or.inr ⟨t, .actor move, status, ev, c, step⟩

/-! ## Predictable selection from the raw tape -/

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ mΩ}
  {J : ℕ → Ω → Option ℕ} {U pad : ℕ → Ω → Ticket} {Yc Yb : ℕ → Ω → ℚ}

/-- Use independent latent entropy for every missing commitment. -/
def completedTickets (J : ℕ → Ω → Option ℕ) (U pad : ℕ → Ω → Ticket)
    (n : ℕ) (ω : Ω) : Ticket :=
  match J n ω with
  | some k => U k ω
  | none => pad n ω

/-- A measurable draw with the given law, independent of the indicated information. -/
def Fresh (μ : Measure Ω) (ν : Measure Ticket) (G : MeasurableSpace Ω) (u : Ω → Ticket) : Prop :=
  letI := mΩ
  Measurable[mΩ] u ∧ μ.map u = ν ∧ Indep (MeasurableSpace.comap u inferInstance) G μ

/-- The entropy and timing assumptions. The pre-draw filtration G may include latent
potential outcomes. On the branch selecting k, it must contain the committed past and
both scores, localized to that branch. Taking the whole space gives predictability of
selection itself. Missingness is known in the completed past before the padding draw. -/
structure FreshDraws (μ : Measure Ω) (F : Filtration ℕ mΩ) (J : ℕ → Ω → Option ℕ)
    (U pad : ℕ → Ω → Ticket) (Yc Yb : ℕ → Ω → ℚ) : Prop where
  /-- Both raw and padding draws have one uniform law. -/
  supply : ∃ (ν : Measure Ticket) (G : Filtration ℕ mΩ),
    (∀ k ≤ Ticket.space, ν.real {t | t.value < k} = (k : ℝ) / 2 ^ 53) ∧
    (∀ k, Fresh μ ν (G k) (U k)) ∧
    (∀ n, Fresh μ ν (pastAndScores F Yc Yb n) (pad n)) ∧
    ∀ n k D, MeasurableSet[pastAndScores F Yc Yb n] D →
      MeasurableSet[G k] (D ∩ {ω | J n ω = some k})
  /-- The padding branch is known before its draw. -/
  missing : ∀ n, MeasurableSet[F n] {ω | J n ω = none}
  /-- Both potential scores are ambient random variables. -/
  scores : ∀ n, pastAndScores F Yc Yb n ≤ mΩ

private theorem split_draw {D : Set Ω} (j : Ω → Option ℕ) (v : Option ℕ → Ω → Ticket)
    (ν : Measure Ticket) (S : Set Ticket) (hS : MeasurableSet S)
    (h : ∀ i, ∃ G : MeasurableSpace Ω, G ≤ mΩ ∧ Fresh μ ν G (v i) ∧
      MeasurableSet[G] (D ∩ {ω | j ω = i})) :
    MeasurableSet ((fun ω => v (j ω) ω) ⁻¹' S ∩ D) ∧
    μ ((fun ω => v (j ω) ω) ⁻¹' S ∩ D) = ν S * μ D := by
  let C := fun i => D ∩ {ω | j ω = i}
  let L := fun i => v i ⁻¹' S ∩ C i
  have dis : Pairwise (Function.onFun Disjoint C) := by
    intro i k ne
    exact Set.disjoint_left.mpr fun ω hi hk => ne (hi.2.symm.trans hk.2)
  have dis' : Pairwise (Function.onFun Disjoint L) := fun i k ne =>
    (dis ne).mono Set.inter_subset_right Set.inter_subset_right
  have part : ⋃ i, C i = D := by
    ext ω
    simp [C]
  have part' : (fun ω => v (j ω) ω) ⁻¹' S ∩ D = ⋃ i, L i := by
    ext ω
    simp [L, C]
  have facts (i) : MeasurableSet (C i) ∧ MeasurableSet (L i) ∧ μ (L i) = ν S * μ (C i) := by
    obtain ⟨G, le, ⟨hm, law, ind⟩, hc⟩ := h i
    refine ⟨le _ hc, (hm hS).inter (le _ hc), ?_⟩
    rw [show L i = v i ⁻¹' S ∩ C i from rfl,
      (Indep_iff _ _ _).mp ind _ _ (comap_measurable _ hS) hc, ← Measure.map_apply hm hS, law]
  rw [part']
  refine ⟨MeasurableSet.iUnion fun i => (facts i).2.1, ?_⟩
  rw [measure_iUnion dis' (fun i => (facts i).2.1),
    tsum_congr (fun i => (facts i).2.2), ENNReal.tsum_mul_left,
    ← measure_iUnion dis (fun i => (facts i).1), part]

/-- Predictable thinning preserves uniformity and independence from the committed past
and potential scores, even if no further eligible enrollment ever occurs. -/
theorem thinning_uniformTickets [IsProbabilityMeasure μ] (h : FreshDraws μ F J U pad Yc Yb) :
    UniformTickets μ F (completedTickets J U pad) Yc Yb := by
  obtain ⟨ν, G, cdf, raw, latent, select⟩ := h.supply
  have branch (n) (S : Set Ticket) (D : Set Ω) (hd : MeasurableSet[pastAndScores F Yc Yb n] D) :
      MeasurableSet (completedTickets J U pad n ⁻¹' S ∩ D) ∧
      μ (completedTickets J U pad n ⁻¹' S ∩ D) = ν S * μ D := by
    let v := fun i : Option ℕ => i.elim (pad n) U
    have eq : completedTickets J U pad n = fun ω => v (J n ω) ω := by
      funext ω
      unfold completedTickets
      cases J n ω <;> rfl
    rw [eq]
    apply split_draw _ _ _ _ MeasurableSpace.measurableSet_top
    rintro (_ | k)
    · exact ⟨_, h.scores n, latent n, hd.inter (Theory.le_pastAndScores F Yc Yb n _ (h.missing n))⟩
    · exact ⟨_, G.le k, raw k, select n k D hd⟩
  have law (n) (S : Set Ticket) : MeasurableSet (completedTickets J U pad n ⁻¹' S) ∧
      μ (completedTickets J U pad n ⁻¹' S) = ν S := by
    simpa using branch n S Set.univ MeasurableSet.univ
  refine ⟨fun n S _ => (law n S).1, fun n k hk => ?_, fun n => ?_⟩
  · change (μ (completedTickets J U pad n ⁻¹' {t | t.value < k})).toReal = _
    rw [(law n {t | t.value < k}).2]
    exact cdf k hk
  · rw [Indep_iff]
    rintro _ D ⟨S, _, rfl⟩ hD
    rw [(law n S).2]
    exact (branch n S D hD).2

/-! ## From Nature to the committed process -/

noncomputable section

/-- Nature supplies both potential outcomes, latent values beyond a finite roster and
the actual exposure process. The latter includes disclosures outside this study. -/
structure Nature (Ω : Type*) (O : Type) where
  /-- Potential responses with the assignments of overlapping studies held fixed. -/
  response : Ω → (StudyId → Option Arm) → Realization O
  padding : ℕ → Ω → Option Arm → O
  /-- Latent randomization for assigned positions beyond the actual roster. -/
  paddingTicket : ℕ → Ω → Ticket
  exposed : ℕ → Ω → UnitId → Prop

/-- The reference potential outcomes in isolation. -/
def Nature.potential (N : Nature Ω O) (ω : Ω) := N.response ω (fun _ => none)

/-- The source closes global intake before exposure. A finalized outcome has been
exposed and equals the unit's reference outcome at its source arm. -/
structure SourceModel (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (N : Nature Ω O) : Prop where
  /-- Includes exposure in other studies and through external channels. -/
  release : ∀ t ω u, N.exposed t ω u → u ∈ (states t ω).journal.released
  /-- Only authoritative final outcomes are delivered. -/
  delivery : ∀ t ω u a o, (states t ω).journal.deliveredOutcomes (id ω) u a = some o →
    N.exposed t ω u ∧ N.potential ω u a = o

/-- Actual assignments to this unit in other studies at the time of observation. -/
def otherArms (st : Store) (id : StudyId) (u : UnitId) (i : StudyId) : Option Arm :=
  if i = id then none else (st.enrollment i u).bind Enrollment.arm

/-- Assigned-design consistency and conditional non-interference. At a fixed
realization, varying the assignments of overlapping studies cannot change the
response to the focal arm. -/
structure SUTVA (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (N : Nature Ω O) : Prop where
  release : ∀ t ω u, N.exposed t ω u → u ∈ (states t ω).journal.released
  delivered : ∀ t ω u a o, (states t ω).journal.deliveredOutcomes (id ω) u a = some o →
    N.exposed t ω u ∧ N.response ω (otherArms (stores states t ω) (id ω) u) u a = o
  stable : ∀ ω u a other, other (id ω) = none → N.response ω other u a = N.potential ω u a

/-- Under non-interference the actual joint assignment yields the reference outcome. -/
theorem SUTVA.sourceModel {N : Nature Ω O} (h : SUTVA states id N) : SourceModel states id N := by
  refine ⟨h.release, fun t ω u a o ho => ?_⟩
  obtain ⟨seen, eq⟩ := h.delivered t ω u a o ho
  rw [h.stable ω u a _ (by simp [otherArms])] at eq
  exact ⟨seen, eq⟩

/-- The selected identity, whenever present on a path, has the specified registration. -/
def RegisteredAs (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (spec : StudySpec) : Prop :=
  ∀ t ω s, (stores states t ω).study (id ω) = some s → s.specification = spec

open Classical in
/-- First state containing eligible commitment n, if it ever exists. -/
def firstCommit (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (n : ℕ) (ω : Ω) :
    Option ℕ :=
  if h : ∃ t, n < (committedEnrollments (stores states t ω) (id ω)).length then
    some (Nat.find h)
  else none

/-- A zero-based, immutable enrollment position. -/
def committed (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (n : ℕ) (ω : Ω) :
    Option Enrollment :=
  (firstCommit states id n ω).bind fun t => (committedEnrollments (stores states t ω) (id ω))[n]?

/-- Nature's one-based outcome stream, indexed before settlement. -/
def outcome (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (N : Nature Ω O)
    (n : ℕ) (ω : Ω) (a : Option Arm) : O :=
  match committed states id (n - 1) ω with
  | some e => N.potential ω e.unit a
  | none => N.padding n ω a

/-- Allocation at the actual pre-enrollment prefix. Use half beyond the roster. -/
def allocationP (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (n : ℕ) (ω : Ω) : ℚ :=
  ((committed states id n ω).bind Enrollment.propensity).getD (1 / 2)

/-- The authoritative valuation, with the runtime's per-arm clipping convention. -/
def score (A : Authority O) (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (spec : StudySpec) (N : Nature Ω O) (a : Option Arm) (n : ℕ) (ω : Ω) : ℚ :=
  valued A spec (outcome states id N n ω a)

/-- Candidate minus baseline after clipping each arm. -/
def difference (A : Authority O) (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (spec : StudySpec) (N : Nature Ω O) (n : ℕ) (ω : Ω) : ℚ :=
  score A states id spec N (some .candidate) n ω - score A states id spec N (some .baseline) n ω

/-- The recorded ticket at each commitment, completed by Nature beyond the roster. -/
def commitmentTicket (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (pad : ℕ → Ω → Ticket) (n : ℕ) (ω : Ω) : Ticket :=
  ((committed states id n ω).map Enrollment.ticket).getD (pad n ω)

/-- Assignment uses the actual ticket and propensity wherever present and the
latent ticket with probability one half beyond the roster. -/
def assignment (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (N : Nature Ω O)
    (n : ℕ) (ω : Ω) : Arm :=
  armOf (allocationP states id (n - 1) ω) (commitmentTicket states id N.paddingTicket (n - 1) ω)

/-- The realized input stream determined by the committed roster and Nature. -/
def committedInputs (A : Authority O) (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (spec : StudySpec) (N : Nature Ω O) : ℕ → Ω → Input :=
  let v := score A states id spec N
  match spec.design with
  | .scored => scoredInputs (v none)
  | .paired => pairedInputs (difference A states id spec N)
  | .direct => directInputs fun n ω => A.host.valuation.value (outcome states id N n ω none)
  | .assigned =>
    let arm := assignment states id N
    assignedInputs arm (allocationP states id)
      (observedScore arm (v (some .candidate)) (v (some .baseline)))

/-- A backend entropy log identifies each eligible commitment with its raw draw.
Absence corresponds exactly to a missing commitment. -/
def FromTape (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId)
    (J : ℕ → Ω → Option ℕ) (U : ℕ → Ω → Ticket) : Prop :=
  ∀ n ω, (committed states id n ω).map Enrollment.ticket = (J n ω).map (fun k => U k ω)

variable {N : Nature Ω O} {spec : StudySpec} {rules : List (List Input → ℚ)}
  [Monad m] [Runtime m]

private theorem committed_eq (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    {t n : ℕ} {ω : Ω} {e : Enrollment}
    (he : (committedEnrollments (stores states t ω) (id ω))[n]? = some e) :
    committed states id n ω = some e := by
  classical
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp he
  have ex : ∃ u, n < (committedEnrollments (stores states u ω) (id ω)).length := ⟨t, lt⟩
  rw [committed, firstCommit, dite_eq_left ex, Option.bind_some]
  exact List.getElem?_eq_some_iff.mpr ⟨Nat.find_spec ex,
    ((roster_mono h sound (id ω) ω (Nat.find_min' ex lt)).getElem (Nat.find_spec ex)).trans eq⟩

/-- A source exposure prevents this unit's subsequent intake, regardless of arm or study. -/
theorem SourceModel.no_enrollment (src : SourceModel states id N)
    (h : ProtocolTrace A B states) (sound : B.Sound A.host) {t : ℕ} {ω : Ω} {u : UnitId}
    (seen : N.exposed t ω u) {v : ℕ} (le : t ≤ v)
    {i : StudyId} {idx : ℕ} {data : EnrollmentData}
    {r : Reply} {q : ProtocolState O B} :
    ¬ ProtocolStep A (states v ω) (.actor (.requestEnrollment i u idx data)) r q := by
  have released : u ∈ (states v ω).journal.released := by
    induction le with
    | refl => exact src.release t ω u seen
    | @step k _ ih =>
      rcases h.2 k ω with same | ⟨_, _, move⟩
      · rw [same]
        exact ih
      · exact (move.sound sound (h.facts sound k ω)).2.1.released u ih
  intro step
  obtain ⟨_, _, _, _, _, _, _, _, _, openIntake, _⟩ := step.request sound (h.facts sound v ω)
  exact openIntake released

private theorem inputs_at (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    {t : ℕ} {ω : Ω} {s : Study}
    (consistent : Consistent (states t ω).journal (id ω) (N.potential ω))
    (hs : (stores states t ω).study (id ω) = some s) :
    inputs (stores states t ω) s =
      prefixOf (committedInputs A states id s.specification N)
        (inputs (stores states t ω) s).length ω := by
  obtain ⟨mem, key⟩ := Store.study_eq_some hs
  have facts : Facts A (stores states t ω) (states t ω).journal := h.facts sound t ω
  have len := inputs_length facts.invariant mem
  rw [← key] at consistent
  have pre := facts.inputs_prefix mem consistent
  refine List.ext_getElem (by simp [prefixOf]) ?_
  intro i hi hj
  have lt := hi.trans_le (len.le.trans (by
    simpa using (facts.ordered s.id).2.2.length_le :
      ((stores states t ω).admissions s.id).length ≤
        (committedEnrollments (stores states t ω) s.id).length))
  have he := committed_eq (id := id) h sound (t := t) (ω := ω) (n := i)
    (e := (committedEnrollments (stores states t ω) s.id)[i])
    (by rw [← key]; exact List.getElem?_eq_getElem lt)
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hj, pre,
    List.getElem?_take_of_lt (hi.trans_le len.le), List.getElem?_map, List.getElem?_eq_getElem lt,
    prefixOf, List.getElem?_map, List.getElem?_range (by rw [← pre]; exact hi)]
  cases hd : s.specification.design <;>
    simp [committedInputs, scoredInputs, pairedInputs, directInputs, assignedInputs,
      observedScore, assignment, commitmentTicket, valuedInput, hd, difference, score,
      outcome, he, allocationP, valued]
  have en := (List.mem_filter.mp (List.getElem_mem lt)).1
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (facts.assigned s mem hd _ en)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    ((facts.invariant.armsWithPropensity s.id _ en) ▸ facts.assigned s mem hd _ en :
      ((committedEnrollments (stores states t ω) s.id)[i].propensity).isSome)
  have arm := facts.invariant.armsFromTickets s.id _ en a p ha hp
  cases a <;> simp [ha, hp, ← arm]

/-- All admitted input lists are prefixes of the same completed process. -/
theorem ProtocolTrace.aligned (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N) :
    ∀ t ω s, (stores states t ω).study (id ω) = some s →
      s.specification = spec ∧ inputs (stores states t ω) s =
        prefixOf (committedInputs A states id spec N) (inputs (stores states t ω) s).length ω := by
  intro t ω s hs
  exact ⟨reg t ω s hs, by
    rw [← reg t ω s hs]
    exact inputs_at (id := id) h sound (fun u a o ho => (src.delivery t ω u a o ho).2) hs⟩

/-- Every eligible commitment, including those still awaiting admission, uses
the selected draw. The two completions also agree at all missing positions. -/
theorem ProtocolTrace.ticketsAligned (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (tape : FromTape states id J U) (pad : ℕ → Ω → Ticket) :
    commitmentTicket states id pad = completedTickets J U pad ∧
    ∀ t ω, ∀ a ∈ (stores states t ω).admissions (id ω),
      ∀ e ∈ (stores states t ω).enrollments (id ω), e.unit = a.unit →
        e.ticket = completedTickets J U pad a.position ω := by
  have eq : commitmentTicket states id pad = completedTickets J U pad := by
    funext n ω
    rw [commitmentTicket, tape, completedTickets]
    cases J n ω <;> rfl
  refine ⟨eq, ?_⟩
  intro t ω a ha e he hu
  have f := h.facts sound t ω
  have atPos := (f.ordered (id ω)).ticket_at f.invariant ha he hu
  rw [List.getElem?_map] at atPos
  obtain ⟨x, hx, ticket⟩ := Option.map_eq_some_iff.mp atPos
  rw [← eq, commitmentTicket, committed_eq (id := id) h sound (t := t) hx]
  exact ticket.symm

/-! ## Tracking the draw that enters the eligible roster -/

private def Changes (A : Authority O) (st after : Store) (move : Move O) (r : Reply) : Prop :=
  Steps A.host st after ∧
  ∀ i n e, (committedEnrollments st i).length ≤ n →
    (committedEnrollments after i)[n]? = some e →
      ∃ u idx data, move = .actor (.requestEnrollment i u idx data) ∧ r = .enrolled e

private theorem unchanged {st after : Store} {move : Move O} {r : Reply}
    (ops : Steps A.host st after) (en : after.enrollmentRows = st.enrollmentRows)
    (ex : after.exclusionRows = st.exclusionRows) : Changes A st after move r := by
  refine ⟨ops, fun i n e le he => ?_⟩
  have eq : committedEnrollments after i = committedEnrollments st i := by
    simp only [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions, en, ex]
  rw [eq, List.getElem?_eq_none le] at he
  cases he

private theorem changes_enroll {id : StudyId} {st after : Store} {u : UnitId} {idx : ℕ}
    {data : EnrollmentData} {e : Enrollment}
    (op : st.enroll A.host id u data e.ticket = .ok (e, after)) :
    Changes A st after (.actor (.requestEnrollment id u idx data)) (.enrolled e) := by
  refine ⟨Relation.ReflTransGen.single (.enroll _ _ _ _ op), ?_⟩
  have update : (∀ i, after.enrollments i = st.enrollments i ++ if id = i then [e] else []) ∧
      (∀ i, ∀ x ∈ st.enrollments i, after.excluded i x.unit = st.excluded i x.unit) := by
    generalize e.ticket = ticket at op
    unfold Store.enroll at op
    split at op <;> try contradiction
    split at op <;> try contradiction
    split at op <;> try contradiction
    rename_i fresh
    split at op <;> try contradiction
    split at op
    · cases op
      exact ⟨fun _ => Store.rowsOf_append _ _ _, fun _ _ _ => rfl⟩
    split at op <;> try contradiction
    cases op
    refine ⟨fun _ => Store.rowsOf_append _ _ _, ?_⟩
    intro i x hx
    by_cases eq : id = i
    · subst i
      simp [Store.excluded, Store.exclusions, Store.rowsOf_append, List.find?_append,
        (Store.enrollment_eq_none.mp fresh x hx).symm]
    · simp [Store.excluded, Store.exclusions, Store.rowsOf_append, eq]
  intro i n x le he
  have eq := List.filter_congr (l := st.enrollments i)
    (p := fun y => y.selected && (after.excluded i y.unit).isNone)
    (q := fun y => y.selected && (st.excluded i y.unit).isNone)
    (fun y hy => by rw [update.2 i y hy])
  unfold committedEnrollments at he le
  rw [update.1, List.filter_append, eq, List.getElem?_append_right le] at he
  have mem := (List.mem_filter.mp (List.mem_of_getElem? he)).1
  split at mem
  · rename_i same
    exact ⟨u, idx, data, by rw [same], by rw [List.mem_singleton.mp mem]⟩
  · contradiction

private theorem drain_steps (sound : B.Sound A.host) {i : StudyId} {es : List Enrollment}
    {b z : B.State} (d : Drain B i b es z) (hi : (B.view b).Invariant) :
    Steps A.host (B.view b) (B.view z) := by
  induction d with
  | nil => exact .refl
  | cons call _ ih =>
    have op := sound.stepOrNone hi (Storage.Ran.admit call)
    exact op.steps.trans (ih (op.invariant hi))

private theorem effects (sound : B.Sound A.host) {p q : ProtocolState O B}
    (hp : p.Invariant A) {move : Move O} {r : Reply} (step : ProtocolStep A p move r q) :
    Changes A p.store q.store move r := by
  cases move with
  | actor a =>
    cases a with
    | register spec =>
      simp only [ProtocolStep, plan, actorPlan] at step
      split at step <;> try exact False.elim step
      obtain ⟨i, b, call, rfl, rfl⟩ := step
      have op : p.store.register A.host i spec = .ok (B.view b) :=
        sound.register _ _ _ _ hp.invariant call
      refine unchanged (Relation.ReflTransGen.single (.register _ _ op)) ?_ ?_ <;>
        simp only [ProtocolState.store] <;> generalize B.view b = after at op ⊢ <;>
        unfold Store.register at op <;> repeat' split at op
      all_goals cases op
      all_goals rfl
    | requestEnrollment i u idx data =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, op, rfl, _⟩ := step.request sound hp
      exact changes_enroll op
    | pause i | continueStudy i =>
      simp only [ProtocolStep, plan, actorPlan, pausePlan] at step
      split at step <;> try exact False.elim step
      obtain ⟨rfl, rfl⟩ := step
      exact unchanged .refl rfl rfl
    | submitVerdicts i vs =>
      simp only [ProtocolStep, plan, actorPlan] at step
      split at step <;> try exact False.elim step
      obtain ⟨e, b, call, rfl, rfl⟩ := step
      have op : p.store.evaluate A.host (B.key i) e.verdicts e.id = .ok (e, B.view b) :=
        (sound.evaluate _ _ _ _ _ hp.invariant call).2
      refine unchanged (Relation.ReflTransGen.single (.evaluate _ _ _ op)) ?_ ?_ <;>
        simp only [ProtocolState.store] <;> generalize B.view b = after at op ⊢ <;>
        generalize e.verdicts = vs, e.id = eid at op <;>
        simp only [Store.evaluate] at op <;> repeat' split at op
      all_goals cases op
      all_goals rfl
    | inspect i =>
      simp only [ProtocolStep, plan, actorPlan] at step
      split at step <;> try exact False.elim step
      obtain ⟨v, b, call, rfl, rfl⟩ := step
      unfold ProtocolState.store
      simp only [sound.read _ _ _ _ call]
      exact unchanged .refl rfl rfl
  | trusted a =>
    cases a with
    | offer u data =>
      simp only [ProtocolStep, plan, trustedPlan] at step
      split at step <;> try exact False.elim step
      obtain ⟨rfl, rfl⟩ := step
      exact unchanged .refl rfl rfl
    | release u =>
      obtain ⟨rfl, rfl⟩ := step
      exact unchanged .refl rfl rfl
    | settlePrefix i =>
      cases hs : p.store.study i with
      | none => simp [ProtocolStep, plan, trustedPlan, hs, Plan.Runs] at step
      | some s =>
        have fixed := (settle_effect sound hp hs step).2.1
        simp only [ProtocolStep, plan, trustedPlan, hs, Plan.Runs] at step
        exact unchanged (drain_steps sound step.1 hp.invariant) fixed.2.1 fixed.2.2.1
    | finalizeOutcome i u a o =>
      have fixed := (finalize_effect sound hp ⟨u, a, o⟩ step).2.1
      refine unchanged ?_ fixed.2.1 fixed.2.2.1
      simp only [ProtocolStep, plan, trustedPlan, finalizePlan] at step
      split at step <;> try exact False.elim step
      split at step <;> try exact False.elim step
      split at step
      · obtain ⟨_, rfl⟩ := step
        exact .refl
      · obtain ⟨_, _, call, _, rfl⟩ := step
        exact (sound.stepOrNone hp.invariant (.score call)).steps

/-- A commitment a step adds to the eligible roster of a study comes from a request for
enrollment in that study and is the enrollment the step replies with. -/
theorem ProtocolStep.commitment (sound : B.Sound A.host) {p q : ProtocolState O B}
    (hp : p.Invariant A) {move : Move O} {r : Reply} (step : ProtocolStep A p move r q)
    {i : StudyId} {n : ℕ} {e : Enrollment}
    (le : (committedEnrollments p.store i).length ≤ n)
    (he : (committedEnrollments q.store i)[n]? = some e) :
    ∃ u idx data, move = .actor (.requestEnrollment i u idx data) ∧ r = .enrolled e :=
  (effects sound hp step).2 i n e le he

/-- The tape cursor just before the first state containing the commitment. -/
def drawIndex (E : Environment A Ω) (actor : ActorStrategy) (id : Ω → StudyId)
    (n : ℕ) (ω : Ω) : Option ℕ :=
  (firstCommit (execTrace E actor) id n ω).map fun t => (runStrategy E actor ω (t - 1)).cursor

private theorem initial_store (E : Environment A Ω) (actor : ActorStrategy) (ω : Ω) :
    stores (execTrace E actor) 0 ω = Store.initial E.budgets := by
  change ((CertifiedState.initial A Tape E.budgets).get E.valid).state.backend = _
  have h := E.valid
  simp only [CertifiedState.initial] at h ⊢
  split
  · rfl
  · rename_i bad
    simp [bad] at h

/-- Each newly committed position comes from a scheduled request for this study.
Its ticket is the raw draw at the cursor immediately before that request. -/
theorem execTrace_commitment (E : Environment A Ω) (actor : ActorStrategy)
    {ω : Ω} {t n : ℕ} {i : StudyId}
    (le : (committedEnrollments (stores (execTrace E actor) t ω) i).length ≤ n)
    (lt : n < (committedEnrollments (stores (execTrace E actor) (t + 1) ω) i).length) :
    E.schedule t ω (runStrategy E actor ω t).history = .actor ∧
    (∃ u idx data, actor (runStrategy E actor ω t).history =
      some (.requestEnrollment i u idx data)) ∧
    (committedEnrollments (stores (execTrace E actor) (t + 1) ω) i)[n].ticket =
      E.raw (runStrategy E actor ω t).cursor ω := by
  let w := runStrategy E actor ω t
  let z := runStrategy E actor ω (t + 1)
  have inside : n < (committedEnrollments z.current.state.store i).length := lt
  rcases advances w actor (fun k => E.raw k ω) (E.schedule t ω w.history) with
    eq | ⟨move, r, ok, chosen⟩
  · change z.current = w.current at eq
    rw [eq] at inside
    exact absurd inside (Nat.not_lt.mpr le)
  · have step : ProtocolStep A w.current.state move r z.current.state := run_step ok
    obtain ⟨u, idx, data, rfl, rfl⟩ :=
      (effects (InMemory.sound A.host) w.current.facts step).2 i n _ le
        (List.getElem?_eq_getElem inside)
    obtain ⟨turn, act⟩ := chosen _ rfl
    exact ⟨turn, ⟨u, idx, data, act⟩, run_request_ticket ok⟩

/-- For every actor strategy the cursor identifies the raw ticket of each eligible commitment.
Other studies, refusals, UUIDs, excluded units and gaps need no separate counting rule. -/
theorem execTrace_fromTape (E : Environment A Ω) (actor : ActorStrategy) (id : Ω → StudyId) :
    FromTape (execTrace E actor) id (drawIndex E actor id) E.raw := by
  classical
  intro n ω
  unfold committed drawIndex firstCommit
  split
  · rename_i h
    have lt := Nat.find_spec h
    have min := fun k => @Nat.find_min _ _ h k
    generalize Nat.find h = t at lt min ⊢
    cases t with
    | zero => simp [initial_store, committedEnrollments, Store.initial, Store.enrollments,
        Store.rowsOf] at lt
    | succ t =>
      have le := Nat.le_of_not_lt (min t (Nat.lt_succ_self t))
      rw [Option.bind_some, Option.map_some, List.getElem?_eq_getElem lt, Option.map_some]
      exact congrArg some (execTrace_commitment E actor le lt).2.2
  · rfl

/-! ## Single-study control -/

/-- The assigned design's scientific null, applied to the two clipped valuations in
eligible commitment order, including latent responses. -/
def AssignedNull (μ : Measure Ω) (F : Filtration ℕ mΩ) (A : Authority O)
    (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (spec : StudySpec)
    (N : Nature Ω O) : Prop :=
  CounterfactualNull μ F spec (score A states id spec N (some .candidate))
    (score A states id spec N (some .baseline))

/-- Entropy, observation timing and predictability of the actual allocation-prefix
propensity. A completed ticket becomes available one filtration step after selection. -/
def Randomization (μ : Measure Ω) (F : Filtration ℕ mΩ) (A : Authority O)
    (states : ℕ → Ω → ProtocolState O B) (id : Ω → StudyId) (spec : StudySpec) (N : Nature Ω O)
    (J : ℕ → Ω → Option ℕ) (U : ℕ → Ω → Ticket) : Prop :=
  FreshDraws μ F J U N.paddingTicket (score A states id spec N (some .candidate))
    (score A states id spec N (some .baseline)) ∧
  (∀ n, Measurable[F (n + 1)] (completedTickets J U N.paddingTicket n)) ∧
  ∀ n, Measurable[F n] (allocationP states id n)

/-- `0 ≤ spec.margin` and equal clipped potential scores, measurable at observation. -/
def SharpNull (F : Filtration ℕ mΩ) (A : Authority O) (states : ℕ → Ω → ProtocolState O B)
    (id : Ω → StudyId) (spec : StudySpec) (N : Nature Ω O) : Prop :=
  let v := score A states id spec N
  0 ≤ spec.margin ∧
  (∀ n, Measurable[F (n + 1)] (v (some .candidate) (n + 1))) ∧
  (∀ n, Measurable[F (n + 1)] (v (some .baseline) (n + 1))) ∧
  ∀ n ω, v (some .candidate) (n + 1) ω = v (some .baseline) (n + 1) ω

private theorem allocation_grid (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (id : Ω → StudyId) (n : ℕ) (ω : Ω) :
    ∃ k : ℕ, 0 < k ∧ k < 2 ^ 53 ∧ allocationP states id n ω = k / 2 ^ 53 := by
  have half : ∃ k : ℕ, 0 < k ∧ k < 2 ^ 53 ∧ (1 / 2 : ℚ) = k / 2 ^ 53 :=
    ⟨2 ^ 52, by decide, by decide, by norm_num⟩
  unfold allocationP committed
  cases firstCommit states id n ω with
  | none => exact half
  | some t =>
    rw [Option.bind_some]
    cases he : (committedEnrollments (stores states t ω) (id ω))[n]? with
    | none => exact half
    | some e =>
      rw [Option.bind_some]
      cases hp : e.propensity with
      | none => exact half
      | some p =>
        exact (h.facts sound t ω).invariant.propensitiesOnGrid (id ω) e
          (List.mem_filter.mp (List.mem_of_getElem? he)).1 p hp

private theorem allocation_floor (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (id : Ω → StudyId) (n : ℕ) (ω : Ω) :
    1 / 2 ^ 53 ≤ allocationP states id n ω ∧ allocationP states id n ω ≤ 1 - 1 / 2 ^ 53 := by
  obtain ⟨k, lo, hi, eq⟩ := allocation_grid h sound id n ω
  rw [eq]
  have h₁ : (1 : ℚ) ≤ k := by exact_mod_cast lo
  have h₂ : (k : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show k + 1 ≤ 2 ^ 53 from hi)
  constructor
  · exact div_le_div_of_nonneg_right h₁ (by positivity)
  · rw [le_sub_iff_add_le, ← add_div]
    exact div_le_one_of_le₀ h₂ (by positivity)

variable [IsProbabilityMeasure μ]

private theorem exogenous (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (tape : FromTape states id J U) (rand : Randomization μ F A states id spec N J U)
    (null : AssignedNull μ F A states id spec N) :
    AssignmentExogenous μ F (assignment states id N) (allocationP states id)
      (score A states id spec N (some .candidate)) (score A states id spec N (some .baseline)) := by
  refine AssignmentExogenous_of_uniformTickets (thinning_uniformTickets rand.1)
    (fun n => (null.candidate_measurable n).mono (F.le _) le_rfl)
    (fun n => (null.baseline_measurable n).mono (F.le _) le_rfl)
    rand.2.2 ?_ rand.2.1 ?_
  · intro n ω
    obtain ⟨k, _, hk, eq⟩ := allocation_grid h sound id n ω
    exact ⟨k, hk.le, eq⟩
  · intro n ω
    rw [assignment, (h.ticketsAligned sound tape N.paddingTicket).1]
    rfl

omit [IsProbabilityMeasure μ] in
private theorem exists_reject (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) {ω : Ω} (rej : ω ∈ protocolRejections A states id) :
    spec.Valid ∧ ω ∈ rejectionSetWith spec rules (committedInputs A states id spec N)
      (fun _ _ => []) := by
  obtain ⟨t, s, e, hs, he, dec⟩ := h.protocolRejections_subset sound id rej
  obtain ⟨mem, key⟩ := Store.study_eq_some hs
  obtain ⟨rfl, pre⟩ := h.aligned sound reg src t ω s hs
  rw [← key] at he
  obtain ⟨d, _, le, _, hd⟩ := rejectNull_has_deciding_evaluation_rules
    (h.facts sound t ω).invariant (h.facts sound t ω).hostSound mem hr he dec
  unfold stores at pre
  rw [pre, prefixOf, ← List.map_take, List.take_range, Nat.min_eq_left le] at hd
  exact ⟨(h.facts sound t ω).invariant.studiesValid s mem, d.prefixLength,
    (decide_rejectNull_iff _ _ _ _ _ _).mpr
      ⟨((decide_rejectNull_iff _ _ _ _ _ _).mp hd).1, fun _ hx => nomatch hx⟩⟩

omit [IsProbabilityMeasure μ] in
private theorem bound_rejections (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules)
    (bound : spec.Valid → μ (rejectionSetWith spec rules (committedInputs A states id spec N)
      (fun _ _ => [])) ≤ ENNReal.ofReal spec.alpha) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha := by
  by_cases hv : spec.Valid
  · exact (measure_mono fun _ hw => (exists_reject sound h reg src hr hw).2).trans (bound hv)
  · rw [Set.eq_empty_of_forall_notMem fun _ hw =>
      hv (exists_reject sound h reg src hr hw).1, measure_empty]
    exact zero_le

/-- Anytime control of stored and returned rejections under a componentwise e-factor
null on the completed Nature process. -/
theorem certified_anytime_typeI_le (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules)
    (null : ∀ rule ∈ rules, EFactorNull μ F (efactorSeqOf spec
      (fun n ω => rule (prefixOf (committedInputs A states id spec N) n ω))
      (committedInputs A states id spec N))) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  bound_rejections sound h reg src hr fun hv => anytime_typeI_le_rules hv null _

/-- Anytime control for scored studies under the conditional clipped valuation null. -/
theorem certified_anytime_typeI_le_score (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .scored)
    (null : ScoreNull μ F spec (score A states id spec N none)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha := by
  refine bound_rejections sound h reg src hr fun hv => ?_
  simp only [committedInputs, hd]
  exact anytime_typeI_le_score_rules hv (by simp [hd]) null (Host.rules?_mem_bounds hr) _

/-- Anytime control for paired studies under the conditional null on the clipped
difference of individually clipped arm values. -/
theorem certified_anytime_typeI_le_paired (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .paired)
    (null : ScoreNull μ F spec (difference A states id spec N)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha := by
  refine bound_rejections sound h reg src hr fun hv => ?_
  simp only [committedInputs, hd]
  exact anytime_typeI_le_paired_rules hv (by simp [hd]) null (Host.rules?_mem_bounds hr) _

/-- Anytime control for direct studies under the e-factor null on raw valuations. -/
theorem certified_anytime_typeI_le_direct (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .direct)
    (null : EFactorNull μ F fun n ω =>
      (A.host.valuation.value (outcome states id N n ω none) : ℝ)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha := by
  refine bound_rejections sound h reg src hr fun hv => ?_
  simp only [committedInputs, hd]
  exact anytime_typeI_le_direct_rules hv (E := fun n ω => A.host.valuation.value
    (outcome states id N n ω none)) null rules _

/-- Anytime control under consistency and non-interference, fresh raw draws and the
counterfactual null. The runtime grid and arm equations supply assignment exogeneity. -/
theorem certified_anytime_typeI_le_assigned (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SUTVA states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states id J U)
    (rand : Randomization μ F A states id spec N J U)
    (null : AssignedNull μ F A states id spec N) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha := by
  refine bound_rejections sound h reg src.sourceModel hr fun hv => ?_
  simp only [committedInputs, hd]
  exact anytime_typeI_le_assigned_rules hv hd (exogenous h sound tape rand null)
    (f := 1 / 2 ^ 53) (by positivity) (allocation_floor h sound id) null
    (Host.rules?_mem_bounds hr) _

/-- The assigned bound when the clipped potential scores coincide pathwise. -/
theorem certified_anytime_typeI_le_assigned_sharp (sound : B.Sound A.host)
    (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SUTVA states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states id J U)
    (rand : Randomization μ F A states id spec N J U)
    (null : SharpNull F A states id spec N) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  certified_anytime_typeI_le_assigned sound h reg src hr hd tape rand
    (CounterfactualNull.of_sharpNull null.1 null.2.1 null.2.2.1 fun n ω =>
      congrArg (clip spec.bound) (null.2.2.2 n ω))

/-! ## Adaptive registration -/

private theorem between (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (ω : Ω) {t u : ℕ} (le : t ≤ u) : Steps A.host (stores states t ω) (stores states u ω) := by
  induction le with
  | refl => exact .refl
  | @step u _ ih =>
    rcases h.2 u ω with same | ⟨_, _, step⟩
    · unfold stores
      rw [same]
      exact ih
    · exact ih.trans (effects sound (h.facts sound u ω) step).1

private theorem persist (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    {ω : Ω} {t u : ℕ} (le : t ≤ u) {s : Study} (mem : s ∈ (stores states t ω).studies) :
    ∃ s' ∈ (stores states u ω).studies, s'.id = s.id ∧ s'.specification = s.specification := by
  obtain ⟨x, hx, hi, hs, _⟩ := (between h sound ω le).specification_immutable mem
  exact ⟨x, hx, hi, hs⟩

private theorem same_spec (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    {ω : Ω} {t : ℕ} {s : Study} (hs : (stores states t ω).study (id ω) = some s)
    (seen : ∃ u x, x ∈ (stores states u ω).studies ∧ x.id = id ω ∧ x.specification = spec) :
    s.specification = spec := by
  obtain ⟨u, x, hx, hi, eq⟩ := seen
  obtain ⟨mem, key⟩ := Store.study_eq_some hs
  obtain ⟨a, ha, ia, sa⟩ := persist h sound (le_max_left t u) mem
  obtain ⟨b, hb, ib, sb⟩ := persist h sound (le_max_right t u) hx
  have same := eq_of_nodup_map (h.facts sound (max t u) ω).invariant.studiesDistinct ha hb
    ((ia.trans key).trans (ib.trans hi).symm)
  exact sa.symm.trans (same ▸ sb.trans eq)

/-- A registration observed once fixes the specification at every occurrence. -/
theorem ProtocolTrace.registeredAs (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (seen : ∀ ω, ∃ t s, s ∈ (stores states t ω).studies ∧ s.id = id ω ∧ s.specification = spec) :
    RegisteredAs states id spec :=
  fun _ ω _ hs => same_spec h sound hs (seen ω)

/-- A countable portfolio can index random registrations with unused slots.
Only active slots have an identity and specification of interest. -/
structure Registration (O : Type) {Ω : Type*} (mΩ : MeasurableSpace Ω) where
  id : Ω → StudyId
  spec : Ω → StudySpec
  active : Set Ω
  truth : Set Ω
  H : MeasurableSpace Ω
  F : Filtration ℕ mΩ
  nature : Nature Ω O

namespace Registration

/-- The level actually spent by this slot, zero if no registration took place. -/
def level (j : Registration O mΩ) : Ω → ℝ := j.active.indicator fun ω => (j.spec ω).alpha

/-- The rejection event evaluated at the random identity. -/
def rejections (j : Registration O mΩ) (A : Authority O)
    (states : ℕ → Ω → ProtocolState O B) : Set Ω :=
  protocolRejections A states j.id

/-- An indexing witness, with no requirement that a registration ever occurs. -/
def Indexed (j : Registration O mΩ) (states : ℕ → Ω → ProtocolState O B) : Prop :=
  ∀ ω ∈ j.active, ∃ t s, s ∈ (stores states t ω).studies ∧ s.id = j.id ω ∧
    s.specification = j.spec ω

open Classical in
/-- The registered rule mixture on completed outcomes at the random identity.
It starts at one and stays at one off the true-null event. -/
def process (j : Registration O mΩ) (A : Authority O)
    (states : ℕ → Ω → ProtocolState O B) (n : ℕ) (ω : Ω) : ℝ :=
  if n = 0 ∨ ω ∉ j.truth then 1 else
    Theory.evidenceProcessWith (j.spec ω) ((A.host.rules? (j.spec ω)).getD [])
      (committedInputs A states j.id (j.spec ω) j.nature) n ω

/-- Registration information, source consistency and the scientific one-step null
on the selected rule mixture. No conditional bound on rejection is presumed. -/
structure Null (j : Registration O mΩ) (A : Authority O) (states : ℕ → Ω → ProtocolState O B)
    (μ : Measure Ω) : Prop where
  indexed : j.Indexed states
  active : j.truth ⊆ j.active
  initial : j.H ≤ j.F 0
  event : MeasurableSet[j.H] j.truth
  predictable : Measurable[j.H] j.level
  source : ∀ ω ∈ j.truth, ∀ t, Consistent (states t ω).journal (j.id ω) (j.nature.potential ω)
  nonneg : ∀ n ω, 0 ≤ j.process A states n ω
  adapted : StronglyAdapted j.F (j.process A states)
  integrable : ∀ n, Integrable (j.process A states n) μ
  drift : ∀ n, μ[j.process A states (n + 1) | j.F n] ≤ᵐ[μ] j.process A states n

/-- Registration information for a design-specific null. Only the specification
on the true-null event is fixed. The slot may be inactive on other paths. -/
structure Setup (j : Registration O mΩ) (states : ℕ → Ω → ProtocolState O B)
    (spec : StudySpec) : Prop where
  indexed : j.Indexed states
  active : j.truth ⊆ j.active
  initial : j.H ≤ j.F 0
  event : MeasurableSet[j.H] j.truth
  predictable : Measurable[j.H] j.level
  fixed : ∀ ω ∈ j.truth, j.spec ω = spec

variable {j : Registration O mΩ}

omit [IsProbabilityMeasure μ] in
private theorem indicator_supermartingale {M : ℕ → Ω → ℝ} (sm : Supermartingale M F μ)
    {S : Set Ω} (hs : MeasurableSet[F 0] S) :
    Supermartingale (fun n => S.indicator (M n)) F μ := by
  have hm (i) := F.mono (Nat.zero_le i) _ hs
  refine ⟨fun i => (sm.stronglyAdapted i).indicator (hm i), fun i k le => ?_,
    fun i => (sm.integrable i).indicator (F.le 0 _ hs)⟩
  refine (condExp_indicator (sm.integrable k) (hm i)).trans_le ?_
  filter_upwards [sm.condExp_ae_le le] with ω hω
  by_cases h : ω ∈ S <;> simp [h, hω]

private theorem rules_nonempty (hv : spec.Valid) (hr : A.host.rules? spec = some rules) :
    rules ≠ [] := by
  unfold Host.rules? at hr
  split at hr
  · rename_i exps he
    cases hr
    simpa only [StakePolicy.rules, ne_eq, List.map_eq_nil_iff] using
      StudySpec.components_ne_nil hv he
  · split at hr <;> try contradiction
    split at hr <;> try contradiction
    rename_i ok
    cases hr
    simp_all

omit [Monad m] [Runtime m] in
private theorem mixture_on_truth (setup : j.Setup states spec)
    (hr : A.host.rules? spec = some rules) (hv : spec.Valid)
    (null : ∀ r ∈ rules, EFactorNull μ j.F (efactorSeqOf spec
      (fun n ω => r (prefixOf (committedInputs A states j.id spec j.nature) n ω))
      (committedInputs A states j.id spec j.nature))) :
    (∀ n ω, 0 ≤ j.process A states n ω) ∧ Supermartingale (j.process A states) j.F μ := by
  let X := committedInputs A states j.id spec j.nature
  let M := Theory.evidenceProcessWith spec rules X
  have sm : Supermartingale M j.F μ :=
    Theory.mean_supermartingale fun r hr => product_supermartingale (null r hr)
  have nn : ∀ n ω, 0 ≤ M n ω :=
    Theory.mixture_nonneg fun r hr => Theory.wealth_nonneg (null r hr).nonneg
  have start : ∀ ω, M 0 ω = 1 :=
    Theory.mixture_zero (rules_nonempty hv hr) fun _ _ => Theory.wealth_zero _
  have eq : j.process A states = fun n =>
      j.truth.indicator (M n) + j.truthᶜ.indicator (fun _ => (1 : ℝ)) := by
    funext n ω
    by_cases ht : ω ∈ j.truth
    · by_cases hz : n = 0
      · subst n
        simp [process, ht, start]
      · simp [process, ht, hz, setup.fixed ω ht, hr, M, X]
    · simp [process, ht]
  rw [eq]
  have event := setup.initial _ setup.event
  refine ⟨fun n ω => ?_, (indicator_supermartingale sm event).add
    (indicator_supermartingale (martingale_const j.F μ (1 : ℝ)).supermartingale event.compl)⟩
  exact add_nonneg (Set.indicator_nonneg (fun ω _ => nn n ω) ω)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

private theorem of_components (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SourceModel states j.id j.nature)
    (hr : A.host.rules? spec = some rules)
    (null : spec.Valid → ∀ r ∈ rules, EFactorNull μ j.F (efactorSeqOf spec
      (fun n ω => r (prefixOf (committedInputs A states j.id spec j.nature) n ω))
      (committedInputs A states j.id spec j.nature))) : j.Null A states μ := by
  have facts : (∀ n ω, 0 ≤ j.process A states n ω) ∧
      Supermartingale (j.process A states) j.F μ := by
    by_cases existsTrue : j.truth.Nonempty
    · obtain ⟨ω, ht⟩ := existsTrue
      obtain ⟨t, s, mem, _, eq⟩ := setup.indexed ω (setup.active ht)
      have hv : spec.Valid := by
        rw [← setup.fixed ω ht, ← eq]
        exact (h.facts sound t ω).invariant.studiesValid s mem
      exact mixture_on_truth setup hr hv (null hv)
    · have eq : j.process A states = fun _ _ => 1 := by
        funext n ω
        simp [process, show ω ∉ j.truth from fun hw => existsTrue ⟨ω, hw⟩]
      rw [eq]
      exact ⟨fun _ _ => zero_le_one, (martingale_const j.F μ (1 : ℝ)).supermartingale⟩
  exact ⟨setup.indexed, setup.active, setup.initial, setup.event, setup.predictable,
    fun ω _ t u a o ho => (src.delivery t ω u a o ho).2, facts.1, facts.2.stronglyAdapted,
    facts.2.integrable, fun n => facts.2.condExp_ae_le (Nat.le_succ n)⟩

/-- Per-rule e-factor nulls on the completed process imply the registration null. -/
theorem Null.of_rules (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SourceModel states j.id j.nature)
    (hr : A.host.rules? spec = some rules)
    (null : ∀ r ∈ rules, EFactorNull μ j.F (efactorSeqOf spec
      (fun n ω => r (prefixOf (committedInputs A states j.id spec j.nature) n ω))
      (committedInputs A states j.id spec j.nature))) : j.Null A states μ :=
  of_components sound h setup src hr fun _ => null

/-- The clipped score null implies the registration null for a scored study. -/
theorem Null.of_score (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SourceModel states j.id j.nature)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .scored)
    (null : ScoreNull μ j.F spec (score A states j.id spec j.nature none)) : j.Null A states μ := by
  refine of_components sound h setup src hr fun hv r hm => ?_
  simp only [committedInputs, hd]
  exact betFactor_efactorNull hv (by simp [hd]) null
    (Λ := fun i ω => r (prefixInputs (score A states j.id spec j.nature none) i ω)) fun i =>
      ⟨Theory.measurable_comp_prefixInputs null.measurable r i,
        fun _ => Host.rules?_mem_bounds hr r hm _⟩

/-- The paired difference null implies the registration null for a paired study. -/
theorem Null.of_paired (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SourceModel states j.id j.nature)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .paired)
    (null : ScoreNull μ j.F spec (difference A states j.id spec j.nature)) : j.Null A states μ := by
  refine of_components sound h setup src hr fun hv r hm => ?_
  simp only [committedInputs, hd]
  let X := pairedInputs (difference A states j.id spec j.nature)
  exact betFactor_efactorNull hv (by simp [hd]) null (Λ := fun i ω => r (prefixOf X i ω)) fun i =>
    ⟨Theory.measurable_comp_prefixOf
      (fun n => Theory.measurable_comp_rat (null.measurable n) Input.paired) r i,
      fun _ => Host.rules?_mem_bounds hr r hm _⟩

/-- A direct valuation's e-factor null implies the registration null. -/
theorem Null.of_direct (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SourceModel states j.id j.nature)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .direct)
    (null : EFactorNull μ j.F fun n ω =>
      (A.host.valuation.value (outcome states j.id j.nature n ω none) : ℝ)) :
    j.Null A states μ := by
  refine Null.of_rules sound h setup src hr fun _ _ => ?_
  simp only [committedInputs, hd]
  exact null

/-- Predictably thinned tickets and the counterfactual null imply the registration
null for an assigned study under consistency and non-interference. -/
theorem Null.of_assigned (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SUTVA states j.id j.nature)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states j.id J U)
    (rand : Randomization μ j.F A states j.id spec j.nature J U)
    (null : AssignedNull μ j.F A states j.id spec j.nature) : j.Null A states μ := by
  have hex := exogenous h sound tape rand null
  let X := committedInputs A states j.id spec j.nature
  have mx (n) : Measurable[j.F (n + 1)] (X (n + 1)) := by
    simp only [X, committedInputs, hd]
    exact Theory.assignedInputs_measurable (hex.arm_measurable n) (hex.propensity_measurable n)
      (Theory.observedScore_measurable (hex.arm_measurable n) (null.candidate_measurable n)
        (null.baseline_measurable n))
  refine of_components sound h setup src.sourceModel hr fun hv r hm => ?_
  have comp := ipw_efactorNull hv hd hex (f := 1 / 2 ^ 53) (by positivity)
    (allocation_floor h sound j.id) null (Λ := fun i ω => r (prefixOf X i ω)) fun i =>
      ⟨Theory.measurable_comp_prefixOf mx r i, fun _ => Host.rules?_mem_bounds hr r hm _⟩
  simpa only [X, committedInputs, hd, Theory.assignedEfactorSeq_eq_efactorSeqOf] using comp

/-- The assigned registration null when the clipped potential scores agree pathwise. -/
theorem Null.of_assigned_sharp (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (setup : j.Setup states spec) (src : SUTVA states j.id j.nature)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states j.id J U)
    (rand : Randomization μ j.F A states j.id spec j.nature J U)
    (null : SharpNull j.F A states j.id spec j.nature) : j.Null A states μ :=
  Null.of_assigned sound h setup src hr hd tape rand
    (CounterfactualNull.of_sharpNull null.1 null.2.1 null.2.2.1 fun n ω =>
      congrArg (clip spec.bound) (null.2.2.2 n ω))

end Registration

variable {j : Registration O mΩ}

omit [IsProbabilityMeasure μ] in
private theorem crossing (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (null : j.Null A states μ) {ω : Ω} (hw : ω ∈ j.truth) (rej : ω ∈ j.rejections A states) :
    ∃ n, 1 / j.level ω ≤ j.process A states n ω := by
  obtain ⟨t, s, e, hs, he, hr⟩ := h.protocolRejections_subset sound j.id rej
  have spec := same_spec (id := j.id) h sound hs (null.indexed ω (null.active hw))
  have pre := inputs_at (id := j.id) h sound (N := j.nature) (null.source ω hw t) hs
  have f : Facts A (stores states t ω) (states t ω).journal := h.facts sound t ω
  obtain ⟨mem, key⟩ := Store.study_eq_some hs
  rw [← key] at he
  obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp (f.rulesResolved s mem)
  obtain ⟨d, _, le, _, dec⟩ :=
    rejectNull_has_deciding_evaluation_rules f.invariant f.hostSound mem hrs he hr
  obtain ⟨window, bound⟩ := s.specification.rejectNull_implies_window _ _ _ dec
  have pos := (f.invariant.studiesValid s mem).window.1.trans_le window
  rw [pre, prefixOf, ← List.map_take, List.take_range, Nat.min_eq_left le] at bound
  refine ⟨d.prefixLength, ?_⟩
  rw [Registration.process, ite_eq_right (not_or.mpr ⟨pos.ne', not_not.mpr hw⟩),
    Registration.level, Set.indicator_of_mem (null.active hw), ← spec, hrs, Option.getD_some,
    Theory.evidenceProcessWith_eq_cast]
  simpa only [prefixOf, Rat.cast_div, Rat.cast_one] using Rat.cast_le (K := ℝ) |>.mpr bound

/-- On any registration-measurable true-null event, the outer measure of rejection
is at most the integral of the adaptive level. The receipt event need not be measurable. -/
theorem certified_anytime_typeI_le_cond (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (null : j.Null A states μ) :
    μ (j.truth ∩ j.rejections A states) ≤
      ∫⁻ ω in j.truth, ENNReal.ofReal (j.level ω) ∂μ := by
  classical
  let α := fun ω => if ω ∈ j.truth then j.level ω else 1
  have hm : Measurable[j.H] α := Measurable.ite null.event null.predictable measurable_const
  have pos : ∀ ω, 0 < α ω := by
    intro ω
    unfold α
    split
    · rename_i hw
      obtain ⟨t, s, mem, _, eq⟩ := null.indexed ω (null.active hw)
      rw [Registration.level, Set.indicator_of_mem (null.active hw), ← eq]
      exact Rat.cast_pos.mpr ((h.facts sound t ω).invariant.studiesValid s mem).alpha.1
    · exact zero_lt_one
  have ht := (null.initial.trans (j.F.le 0)) _ null.event
  have sm := supermartingale_nat null.adapted null.integrable null.drift
  let C := {ω | ∃ n, 1 / α ω ≤ j.process A states n ω}
  have hc : MeasurableSet C := by
    unfold C
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le
      (measurable_const.div (hm.mono (null.initial.trans (j.F.le 0)) le_rfl))
      ((null.adapted n).measurable.mono (j.F.le n) le_rfl)
  have sub : j.truth ∩ j.rejections A states ⊆ C ∩ j.truth := by
    rintro ω ⟨hw, hr⟩
    refine ⟨?_, hw⟩
    simpa only [C, Set.mem_ofPred_eq, α, ite_eq_left hw] using crossing sound h null hw hr
  refine (measure_mono sub).trans ?_
  rw [← Measure.restrict_apply hc, ← lintegral_indicator_one hc]
  refine (ville_cond sm (by simp [Registration.process]) null.nonneg
    null.initial null.event hm pos).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem ht] with ω hw
  simp [α, hw]

/-! ## Funding over an unbounded registration horizon -/

private theorem budgets_step {st after : Store} {host : Host O} (op : Step host st after) :
    after.errorBudgets = st.errorBudgets := by
  cases op <;> rename_i h
  all_goals
    first
    | unfold Store.register at h
    | unfold Store.enroll at h
    | unfold Store.score at h
    | unfold Store.admit at h
    | simp only [Store.evaluate] at h
    repeat' split at h
  all_goals cases h
  all_goals rfl

private theorem budgets_steps {st after : Store} {host : Host O} (ops : Steps host st after) :
    after.errorBudgets = st.errorBudgets := by
  induction ops with
  | refl => rfl
  | tail _ op ih => exact (budgets_step op).trans ih

variable {ι : Type*} {jobs : ι → Registration O mΩ} {b : ErrorBudget}

/-- Indexing conditions for a portfolio. Only active registrations must be distinct,
and each named account must be b. Certification itself supplies mandatory funding. -/
structure Portfolio (states : ℕ → Ω → ProtocolState O B) (jobs : ι → Registration O mΩ)
    (b : ErrorBudget) : Prop where
  account : ∀ ω, b ∈ (stores states 0 ω).errorBudgets
  distinct : ∀ ω, Set.InjOn (fun i => (jobs i).id ω) {i | ω ∈ (jobs i).active}
  belongs : ∀ i ω, ω ∈ (jobs i).active → ∀ a, ((jobs i).spec ω).budgetAccount = some a → a = b.id

private theorem finite_spend {κ : Type*} [Fintype κ] (sound : B.Sound A.host)
    (h : ProtocolTrace A B states) (book : Portfolio states jobs b)
    (idx : ∀ i, (jobs i).Indexed states) (ω : Ω) (f : κ → ι) (inj : Function.Injective f)
    (active : ∀ k, ω ∈ (jobs (f k)).active) :
    ∑ k, ENNReal.ofReal ((jobs (f k)).level ω) ≤ ENNReal.ofReal b.bound := by
  classical
  choose t s mem key spec using fun k => idx (f k) ω (active k)
  let u := Finset.univ.sup t
  have facts : Facts A (stores states u ω) (states u ω).journal := h.facts sound u ω
  have hb : b ∈ (stores states u ω).errorBudgets := by
    rw [budgets_steps (between h sound ω (Nat.zero_le u))]
    exact book.account ω
  have charges (k : κ) : ∃ c ∈ (stores states u ω).errorBudgetCharges,
      c.study = (jobs (f k)).id ω ∧ c.account = b.id ∧ c.alpha = ((jobs (f k)).spec ω).alpha := by
    have le : t k ≤ u := Finset.le_sup (f := t) (Finset.mem_univ k)
    obtain ⟨x, hx, hi, hs⟩ := persist h sound le (mem k)
    have eq := hs.trans (spec k)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (facts.funded hx)
    have account := book.belongs (f k) ω (active k) a (eq ▸ ha)
    obtain ⟨c, hc, ic, ac, level⟩ := facts.charges x hx a ha
    exact ⟨c, hc, ic.trans (hi.trans (key k)), ac.trans account, by rw [level, eq]⟩
  have sum := sum_alpha_le_bound facts.invariant hb
    (ids := fun k => (jobs (f k)).id ω)
    (fun k l he => inj (book.distinct ω (active k) (active l) he)) charges
  have pos (k : κ) : 0 ≤ ((jobs (f k)).spec ω).alpha := by
    rw [← spec k]
    exact ((h.facts sound (t k) ω).invariant.studiesValid _ (mem k)).alpha.1.le
  simp only [Registration.level, Set.indicator_of_mem (active _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => Rat.cast_nonneg.mpr (pos k))]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast sum)

/-- Every finite set of active registrations coexists in a later certified store.
Its charges bound the full pathwise sum, including arbitrarily late registrations. -/
theorem ProtocolTrace.spent_le (h : ProtocolTrace A B states) (sound : B.Sound A.host)
    (book : Portfolio states jobs b) (idx : ∀ i, (jobs i).Indexed states) (ω : Ω) :
    ∑' i, ENNReal.ofReal ((jobs i).level ω) ≤ ENNReal.ofReal b.bound := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let a := s.filter fun i => ω ∈ (jobs i).active
  have bound := finite_spend sound h book idx ω (fun i : a => i.val)
    Subtype.val_injective (fun i => (Finset.mem_filter.mp i.property).2)
  rw [← Finset.sum_subtype a (fun _ => Iff.rfl) (fun i => ENNReal.ofReal ((jobs i).level ω))]
    at bound
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm) bound
  intro i hi ha
  have absent : ω ∉ (jobs i).active := fun hw => ha (Finset.mem_filter.mpr ⟨hi, hw⟩)
  simp [Registration.level, absent]

variable [Countable ι]

private theorem sum_false_le (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ) :
    ∑' i, μ ((jobs i).truth ∩ (jobs i).rejections A states) ≤ ENNReal.ofReal b.bound := by
  have hm (i) : Measurable (jobs i).level :=
    (null i).predictable.mono ((null i).initial.trans ((jobs i).F.le 0)) le_rfl
  calc
    _ ≤ ∑' i, ∫⁻ ω, ENNReal.ofReal ((jobs i).level ω) ∂μ :=
      ENNReal.tsum_le_tsum fun i => (certified_anytime_typeI_le_cond sound h (null i)).trans
        (setLIntegral_le_lintegral _ _)
    _ = ∫⁻ ω, ∑' i, ENNReal.ofReal ((jobs i).level ω) ∂μ :=
      (lintegral_tsum fun i => (hm i).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal b.bound ∂μ :=
      lintegral_mono (h.spent_le sound book fun i => (null i).indexed)
    _ = _ := by simp

/-- The account bounds the lower integral of the distinct certified false-rejection
count, even for nonmeasurable rejection events. -/
theorem certified_expected_falseRejections_le (sound : B.Sound A.host)
    (h : ProtocolTrace A B states) (book : Portfolio states jobs b)
    (null : ∀ i, (jobs i).Null A states μ) :
    ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections A states).indicator
      (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound := by
  let event (i : ι) := (jobs i).truth ∩ (jobs i).rejections A states
  calc
    _ ≤ ∫⁻ ω, ∑' i, (toMeasurable μ (event i)).indicator (1 : Ω → ENNReal) ω ∂μ :=
      lintegral_mono fun ω => ENNReal.tsum_le_tsum fun i =>
        Set.indicator_le_indicator_of_subset (subset_toMeasurable μ (event i))
          (fun _ => zero_le_one) ω
    _ = ∑' i, μ (event i) := by
      rw [lintegral_tsum (f := fun i => (toMeasurable μ (event i)).indicator (1 : Ω → ENNReal))
        fun i => (measurable_const.indicator (measurableSet_toMeasurable μ (event i))).aemeasurable]
      simp_rw [lintegral_indicator_one (measurableSet_toMeasurable μ _), measure_toMeasurable]
    _ ≤ _ := sum_false_le sound h book null

/-- The outer measure of at least one true-null rejection is bounded by the account. -/
theorem certified_familywise_error_le (sound : B.Sound A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ) :
    μ (⋃ i, (jobs i).truth ∩ (jobs i).rejections A states) ≤ ENNReal.ofReal b.bound :=
  (measure_iUnion_le _).trans (sum_false_le sound h book null)

end

end Savi.Protocol

namespace Savi.InMemory

/-! Every actor strategy generates a certified trace and a matching entropy log.
The statistical bounds apply to every strategy whose execution satisfies the stated
source, entropy and scientific hypotheses. No further behavior is required. -/

open Savi.Protocol

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ mΩ} {O : Type} {A : Authority O} {id : Ω → StudyId} {spec : StudySpec}
  {N : Nature Ω O} {rules : List (List Input → ℚ)}
  {j : Registration O mΩ} {ι : Type*} [Countable ι] {jobs : ι → Registration O mΩ}
  {b : ErrorBudget}

/-- Componentwise anytime control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SourceModel (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules)
    (null : ∀ rule ∈ rules, EFactorNull μ F (efactorSeqOf spec
      (fun n ω => rule (prefixOf (committedInputs A (execTrace E actor) id spec N) n ω))
      (committedInputs A (execTrace E actor) id spec N))) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le (sound A.host) (execTrace_protocolTrace E actor)
    reg src hr null

/-- Scored anytime control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_score (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SourceModel (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .scored)
    (null : ScoreNull μ F spec (score A (execTrace E actor) id spec N none)) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_score (sound A.host) (execTrace_protocolTrace E actor)
    reg src hr hd null

/-- Paired anytime control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_paired (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SourceModel (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .paired)
    (null : ScoreNull μ F spec (difference A (execTrace E actor) id spec N)) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_paired (sound A.host) (execTrace_protocolTrace E actor)
    reg src hr hd null

/-- Direct e-factor control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_direct (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SourceModel (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .direct)
    (null : EFactorNull μ F fun n ω =>
      (A.host.valuation.value (outcome (execTrace E actor) id N n ω none) : ℝ)) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_direct (sound A.host) (execTrace_protocolTrace E actor)
    reg src hr hd null

/-- Randomized assignment control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_assigned (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SUTVA (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (rand : Randomization μ F A (execTrace E actor) id spec N
      (drawIndex E actor id) E.raw)
    (null : AssignedNull μ F A (execTrace E actor) id spec N) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned (sound A.host) (execTrace_protocolTrace E actor)
    reg src hr hd (execTrace_fromTape E actor id) rand null

/-- Sharp-null assignment control under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_assigned_sharp (E : Environment A Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execTrace E actor) id spec) (src : SUTVA (execTrace E actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (rand : Randomization μ F A (execTrace E actor) id spec N
      (drawIndex E actor id) E.raw)
    (null : SharpNull F A (execTrace E actor) id spec N) :
    μ (protocolRejections A (execTrace E actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned_sharp (sound A.host)
    (execTrace_protocolTrace E actor) reg src hr hd (execTrace_fromTape E actor id) rand null

/-- Conditional control at registration under the stated hypotheses on the executed trace. -/
theorem certified_anytime_typeI_le_cond (E : Environment A Ω) (actor : ActorStrategy)
    (null : j.Null A (execTrace E actor) μ) :
    μ (j.truth ∩ j.rejections A (execTrace E actor)) ≤
      ∫⁻ ω in j.truth, ENNReal.ofReal (j.level ω) ∂μ :=
  Protocol.certified_anytime_typeI_le_cond (sound A.host) (execTrace_protocolTrace E actor)
    null

/-- The account bounds the lower integral of the false-rejection count on the executed trace. -/
theorem certified_expected_falseRejections_le (E : Environment A Ω) (actor : ActorStrategy)
    (book : Portfolio (execTrace E actor) jobs b)
    (null : ∀ i, (jobs i).Null A (execTrace E actor) μ) :
    ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections A (execTrace E actor)).indicator
      (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_expected_falseRejections_le (sound A.host) (execTrace_protocolTrace E actor)
    book null

/-- Familywise error control under the stated hypotheses on the executed trace. -/
theorem certified_familywise_error_le (E : Environment A Ω) (actor : ActorStrategy)
    (book : Portfolio (execTrace E actor) jobs b)
    (null : ∀ i, (jobs i).Null A (execTrace E actor) μ) :
    μ (⋃ i, (jobs i).truth ∩ (jobs i).rejections A (execTrace E actor)) ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_familywise_error_le (sound A.host) (execTrace_protocolTrace E actor)
    book null

end Savi.InMemory
