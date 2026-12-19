import Savi.Soundness
import Savi.ProtocolSoundness
import Savi.Store
import Savi.ProtocolStore

/-!
# Soundness of traces of the PostgreSQL runtime

The bounds of `Savi.Soundness` on the stores of a trace of the PostgreSQL
runtime, under the obligations of `Savi.Store.Postgres.Faithful` and under
the contract of its generated queries (`Savi.Store.Postgres.Contract`). The
bounds of `Savi.ProtocolSoundness` on the trace an actor strategy executes
through `Savi.ProtocolStore.runMoveWith` over a backend of the protocol's
checked queries, under `Savi.ProtocolStore.ProtocolSqlContract`.
-/

open MeasureTheory

namespace Savi.Store.Postgres

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Outcome : Type}
  {B : Storage (Postgres Outcome) Error} {env : Env Outcome} {states : ℕ → Ω → B.State}
  {id : StudyId} {spec : StudySpec} {rules : List (List Input → ℚ)}

/-- The stores of a trace of the PostgreSQL runtime under `Postgres.Faithful` are a sound
trace. -/
theorem soundTrace (h : Faithful B env) (htr : B.Trace env.host states) :
    SoundTrace env.host (B.stores states) :=
  (sound h).soundTrace htr

/-- A rejection returned by PostgreSQL `evaluate` between trace states belongs to the trace. -/
theorem evaluate_rejectNull (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t t' : ℕ} {verdicts : List Verdict} {e : Evaluation}
    (hrun : B.Runs (Runtime.evaluate id verdicts) (states t ω) (.ok e) (states t' ω))
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) :=
  (sound h).evaluate_rejectNull htr hrun hr

/-- A rejection returned by PostgreSQL `resume` at a trace state belongs to the trace. -/
theorem resume_rejectNull (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t : ℕ} {e : Evaluation} {s' : B.State}
    (hrun : B.Runs (Runtime.resume id) (states t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) :=
  (sound h).resume_rejectNull htr hrun hr

/-- A rejection in a PostgreSQL view or through its terminal pointer belongs to the trace. -/
theorem read_rejectNull (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t : ℕ} {v : StudyView} {s' : B.State}
    (hrun : B.Runs (Runtime.read id) (states t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind (B.view (states t ω)).evaluation = some e ∧
        e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) :=
  (sound h).read_rejectNull htr hrun hr

/-- A PostgreSQL evaluation between trace states that rejects at a registered
identity witnesses a trace rejection at that identity. -/
theorem evaluate_rejectNull_of_registered (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t t' : ℕ} {s : Study} {verdicts : List Verdict} {e : Evaluation}
    (hs : (B.view (states t ω)).study id = some s)
    (hrun : B.Runs (Runtime.evaluate id verdicts) (states t ω) (.ok e) (states t' ω))
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  (sound h).evaluate_rejectNull_of_registered htr hs hrun hr

/-- A PostgreSQL resumption at a registered identity that rejects at a trace
state witnesses a trace rejection at that identity. -/
theorem resume_rejectNull_of_registered (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t : ℕ} {s : Study} {e : Evaluation} {s' : B.State}
    (hs : (B.view (states t ω)).study id = some s)
    (hrun : B.Runs (Runtime.resume id) (states t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  (sound h).resume_rejectNull_of_registered htr hs hrun hr

/-- A PostgreSQL read at a registered identity witnesses a trace rejection at
that identity if the view or its terminal pointer shows a rejection. -/
theorem read_rejectNull_of_registered (h : Faithful B env) (htr : B.Trace env.host states)
    {ω : Ω} {t : ℕ} {s : Study} {v : StudyView} {s' : B.State}
    (hs : (B.view (states t ω)).study id = some s)
    (hrun : B.Runs (Runtime.read id) (states t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind (B.view (states t ω)).evaluation = some e ∧
        e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  (sound h).read_rejectNull_of_registered htr hs hrun hr

/-- `anytime_typeI_le_trace` on a trace of the PostgreSQL runtime under `Postgres.Faithful`. -/
theorem anytime_typeI_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    (h : Faithful B env) (htr : B.Trace env.host states)
    (hrules : env.host.rules? spec = some rules) {X : ℕ → Ω → Input}
    (hX : Aligned (B.stores states) id spec X)
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf spec (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound h).anytime_typeI_le_trace htr hrules hX hnull

/-- `anytime_typeI_le_trace_score` on a trace of the PostgreSQL runtime under
`Postgres.Faithful`. -/
theorem anytime_typeI_le_trace_score {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Faithful B env) (htr : B.Trace env.host states)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (scoredInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound h).anytime_typeI_le_trace_score htr hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_paired` on a trace of the PostgreSQL runtime under
`Postgres.Faithful`. -/
theorem anytime_typeI_le_trace_paired {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Faithful B env) (htr : B.Trace env.host states)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (pairedInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound h).anytime_typeI_le_trace_paired htr hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_direct` on a trace of the PostgreSQL runtime under
`Postgres.Faithful`. -/
theorem anytime_typeI_le_trace_direct {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Faithful B env) (htr : B.Trace env.host states)
    (hrules : env.host.rules? spec = some rules)
    {E : ℕ → Ω → ℚ} (hX : Aligned (B.stores states) id spec (directInputs E))
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound h).anytime_typeI_le_trace_direct htr hrules hX hnull

/-- `anytime_typeI_le_trace_assigned` on a trace of the PostgreSQL runtime under
`Postgres.Faithful`. -/
theorem anytime_typeI_le_trace_assigned {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Faithful B env) (htr : B.Trace env.host states)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design = .assigned) {T : ℕ → Ω → Ticket} {A : ℕ → Ω → Arm}
    {P Yc Yb : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (assignedInputs A P (observedScore A Yc Yb)))
    (hT : TicketsAligned (B.stores states) id T) (huniform : UniformTickets μ F T Yc Yb)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n)) (hP : ∀ n, Measurable[F n] (P n))
    (hnull : CounterfactualNull μ F spec Yc Yb) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound h).anytime_typeI_le_trace_assigned htr hrules hdesign hX hT huniform hTF hP hnull

/-- `expected_falseRejections_le_trace` on a trace of the PostgreSQL runtime under
`Postgres.Faithful`. -/
theorem expected_falseRejections_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : Faithful B env) (htr : B.Trace env.host states) (specs : List StudySpec)
    (ids : Fin specs.length → StudyId)
    (hids : Function.Injective ids) (F : Fin specs.length → Filtration ℕ mΩ)
    (rules : Fin specs.length → List (List Input → ℚ))
    (hrules : ∀ i, env.host.rules? (specs.get i) = some (rules i))
    (NullHolds : Fin specs.length → Prop) (X : Fin specs.length → ℕ → Ω → Input)
    (hX : ∀ i, Aligned (B.stores states) (ids i) (specs.get i) (X i))
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (specs.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    {t₀ : ℕ} {ω₀ : Ω} {b : ErrorBudget} (hb : b ∈ ((B.stores states) t₀ ω₀).errorBudgets)
    (hcharged : ∀ i, ∃ c ∈ ((B.stores states) t₀ ω₀).errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (traceFalseRejectionCount (B.stores states) ids NullHolds ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal b.bound :=
  (sound h).expected_falseRejections_le_trace htr specs ids hids F rules hrules NullHolds X hX
    hnull hb hcharged

/-! ### Under the contract of the generated queries -/

variable {D : Storage DbM Error} {dstates : ℕ → Ω → (storage D env).State}

/-- The stores of a trace of the PostgreSQL runtime under `Postgres.Contract` are a sound
trace. -/
theorem soundTrace_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates) :
    SoundTrace env.host ((storage D env).stores dstates) :=
  (sound_of_contract h).soundTrace htr

/-- `evaluate_rejectNull` under `Postgres.Contract`. -/
theorem evaluate_rejectNull_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t t' : ℕ} {verdicts : List Verdict} {e : Evaluation}
    (hrun : (storage D env).Runs (Runtime.evaluate id verdicts) (dstates t ω) (.ok e)
      (dstates t' ω))
    (hr : e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) ((storage D env).key id) :=
  (sound_of_contract h).evaluate_rejectNull htr hrun hr

/-- `resume_rejectNull` under `Postgres.Contract`. -/
theorem resume_rejectNull_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t : ℕ} {e : Evaluation} {s' : (storage D env).State}
    (hrun : (storage D env).Runs (Runtime.resume id) (dstates t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) ((storage D env).key id) :=
  (sound_of_contract h).resume_rejectNull htr hrun hr

/-- `read_rejectNull` under `Postgres.Contract`. -/
theorem read_rejectNull_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t : ℕ} {v : StudyView} {s' : (storage D env).State}
    (hrun : (storage D env).Runs (Runtime.read id) (dstates t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind ((storage D env).view (dstates t ω)).evaluation =
        some e ∧ e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) ((storage D env).key id) :=
  (sound_of_contract h).read_rejectNull htr hrun hr

/-- `evaluate_rejectNull_of_registered` under `Postgres.Contract`. -/
theorem evaluate_rejectNull_of_registered_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t t' : ℕ} {s : Study} {verdicts : List Verdict} {e : Evaluation}
    (hs : ((storage D env).view (dstates t ω)).study id = some s)
    (hrun : (storage D env).Runs (Runtime.evaluate id verdicts) (dstates t ω) (.ok e)
      (dstates t' ω))
    (hr : e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) id :=
  (sound_of_contract h).evaluate_rejectNull_of_registered htr hs hrun hr

/-- `resume_rejectNull_of_registered` under `Postgres.Contract`. -/
theorem resume_rejectNull_of_registered_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t : ℕ} {s : Study} {e : Evaluation} {s' : (storage D env).State}
    (hs : ((storage D env).view (dstates t ω)).study id = some s)
    (hrun : (storage D env).Runs (Runtime.resume id) (dstates t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) id :=
  (sound_of_contract h).resume_rejectNull_of_registered htr hs hrun hr

/-- `read_rejectNull_of_registered` under `Postgres.Contract`. -/
theorem read_rejectNull_of_registered_of_contract (h : Contract D env)
    (htr : (storage D env).Trace env.host dstates)
    {ω : Ω} {t : ℕ} {s : Study} {v : StudyView} {s' : (storage D env).State}
    (hs : ((storage D env).view (dstates t ω)).study id = some s)
    (hrun : (storage D env).Runs (Runtime.read id) (dstates t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind ((storage D env).view (dstates t ω)).evaluation =
        some e ∧ e.decision = .rejectNull) :
    ω ∈ traceRejections ((storage D env).stores dstates) id :=
  (sound_of_contract h).read_rejectNull_of_registered htr hs hrun hr

/-- `anytime_typeI_le_trace` on a trace of the PostgreSQL runtime under `Postgres.Contract`. -/
theorem anytime_typeI_le_trace_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Contract D env) (htr : (storage D env).Trace env.host dstates)
    (hrules : env.host.rules? spec = some rules) {X : ℕ → Ω → Input}
    (hX : Aligned ((storage D env).stores dstates) id spec X)
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf spec (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (traceRejections ((storage D env).stores dstates) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound_of_contract h).anytime_typeI_le_trace htr hrules hX hnull

/-- `anytime_typeI_le_trace_score` on a trace of the PostgreSQL runtime under
`Postgres.Contract`. -/
theorem anytime_typeI_le_trace_score_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Contract D env) (htr : (storage D env).Trace env.host dstates)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {S : ℕ → Ω → ℚ}
    (hX : Aligned ((storage D env).stores dstates) id spec (scoredInputs S))
    (hnull : ScoreNull μ F spec S) :
    μ (traceRejections ((storage D env).stores dstates) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound_of_contract h).anytime_typeI_le_trace_score htr hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_paired` on a trace of the PostgreSQL runtime under
`Postgres.Contract`. -/
theorem anytime_typeI_le_trace_paired_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Contract D env) (htr : (storage D env).Trace env.host dstates)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {S : ℕ → Ω → ℚ}
    (hX : Aligned ((storage D env).stores dstates) id spec (pairedInputs S))
    (hnull : ScoreNull μ F spec S) :
    μ (traceRejections ((storage D env).stores dstates) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound_of_contract h).anytime_typeI_le_trace_paired htr hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_direct` on a trace of the PostgreSQL runtime under
`Postgres.Contract`. -/
theorem anytime_typeI_le_trace_direct_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Contract D env) (htr : (storage D env).Trace env.host dstates)
    (hrules : env.host.rules? spec = some rules)
    {E : ℕ → Ω → ℚ} (hX : Aligned ((storage D env).stores dstates) id spec (directInputs E))
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) :
    μ (traceRejections ((storage D env).stores dstates) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound_of_contract h).anytime_typeI_le_trace_direct htr hrules hX hnull

/-- `anytime_typeI_le_trace_assigned` on a trace of the PostgreSQL runtime under
`Postgres.Contract`. -/
theorem anytime_typeI_le_trace_assigned_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (h : Contract D env) (htr : (storage D env).Trace env.host dstates)
    (hrules : env.host.rules? spec = some rules)
    (hdesign : spec.design = .assigned) {T : ℕ → Ω → Ticket} {A : ℕ → Ω → Arm}
    {P Yc Yb : ℕ → Ω → ℚ}
    (hX : Aligned ((storage D env).stores dstates) id spec
      (assignedInputs A P (observedScore A Yc Yb)))
    (hT : TicketsAligned ((storage D env).stores dstates) id T)
    (huniform : UniformTickets μ F T Yc Yb)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n)) (hP : ∀ n, Measurable[F n] (P n))
    (hnull : CounterfactualNull μ F spec Yc Yb) :
    μ (traceRejections ((storage D env).stores dstates) id) ≤ ENNReal.ofReal spec.alpha :=
  (sound_of_contract h).anytime_typeI_le_trace_assigned htr hrules hdesign hX hT huniform hTF hP
    hnull

/-- `expected_falseRejections_le_trace` on a trace of the PostgreSQL runtime under
`Postgres.Contract`. -/
theorem expected_falseRejections_le_trace_of_contract {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : Contract D env) (htr : (storage D env).Trace env.host dstates) (specs : List StudySpec)
    (ids : Fin specs.length → StudyId)
    (hids : Function.Injective ids) (F : Fin specs.length → Filtration ℕ mΩ)
    (rules : Fin specs.length → List (List Input → ℚ))
    (hrules : ∀ i, env.host.rules? (specs.get i) = some (rules i))
    (NullHolds : Fin specs.length → Prop) (X : Fin specs.length → ℕ → Ω → Input)
    (hX : ∀ i, Aligned ((storage D env).stores dstates) (ids i) (specs.get i) (X i))
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (specs.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    {t₀ : ℕ} {ω₀ : Ω} {b : ErrorBudget}
    (hb : b ∈ (((storage D env).stores dstates) t₀ ω₀).errorBudgets)
    (hcharged : ∀ i, ∃ c ∈ (((storage D env).stores dstates) t₀ ω₀).errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal
        (traceFalseRejectionCount ((storage D env).stores dstates) ids NullHolds ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal b.bound :=
  (sound_of_contract h).expected_falseRejections_le_trace htr specs ids hids F rules hrules
    NullHolds X hX hnull hb hcharged

end Savi.Store.Postgres

namespace Savi.Store.Postgres

open Savi.Protocol

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ mΩ} {O : Type} {A : Authority O} {id : Ω → StudyId} {spec : StudySpec}
  {N : Nature Ω O} {rules : List (List Input → ℚ)}
  {j : Registration O mΩ} {ι : Type*} [Countable ι] {jobs : ι → Registration O mΩ}
  {b : ErrorBudget}

variable {J : ℕ → Ω → Option ℕ} {U : ℕ → Ω → Ticket}
  {B : Storage (Postgres O) Error} {env : Env O}
  {states : ℕ → Ω → ProtocolState O B}

private theorem certifiedSound (faithful : Faithful B env) (host : env.host = A.host) :
    B.Sound A.host := host ▸ sound faithful

/-- Componentwise anytime control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules)
    (null : ∀ rule ∈ rules, EFactorNull μ F (efactorSeqOf spec
      (fun n ω => rule (prefixOf (committedInputs A states id spec N) n ω))
      (committedInputs A states id spec N))) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le (certifiedSound faithful host) h
    reg src hr null

/-- Scored anytime control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_score (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .scored)
    (null : ScoreNull μ F spec (Protocol.score A states id spec N none)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_score (certifiedSound faithful host) h
    reg src hr hd null

/-- Paired anytime control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_paired (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .paired)
    (null : ScoreNull μ F spec (difference A states id spec N)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_paired (certifiedSound faithful host) h
    reg src hr hd null

/-- Direct e-factor control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_direct (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SourceModel states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .direct)
    (null : EFactorNull μ F fun n ω =>
      (A.host.valuation.value (outcome states id N n ω none) : ℝ)) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_direct (certifiedSound faithful host) h
    reg src hr hd null

/-- Randomized assignment control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_assigned (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SUTVA states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states id J U)
    (rand : Randomization μ F A states id spec N J U)
    (null : AssignedNull μ F A states id spec N) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned (certifiedSound faithful host) h
    reg src hr hd tape rand null

/-- Sharp-null assignment control for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_assigned_sharp (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (reg : RegisteredAs states id spec) (src : SUTVA states id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (tape : FromTape states id J U)
    (rand : Randomization μ F A states id spec N J U)
    (null : SharpNull F A states id spec N) :
    μ (protocolRejections A states id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned_sharp (certifiedSound faithful host) h
    reg src hr hd tape rand null

/-- Conditional control at registration for a faithful PostgreSQL backend. -/
theorem certified_anytime_typeI_le_cond (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (null : j.Null A states μ) :
    μ (j.truth ∩ j.rejections A states) ≤
      ∫⁻ ω in j.truth, ENNReal.ofReal (j.level ω) ∂μ :=
  Protocol.certified_anytime_typeI_le_cond (certifiedSound faithful host) h
    null

/-- The account bounds the lower integral of the false-rejection count on a faithful backend. -/
theorem certified_expected_falseRejections_le (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ) :
    ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections A states).indicator
      (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_expected_falseRejections_le (certifiedSound faithful host) h
    book null

/-- Familywise error control for a faithful PostgreSQL backend. -/
theorem certified_familywise_error_le (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ) :
    μ (⋃ i, (jobs i).truth ∩ (jobs i).rejections A states) ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_familywise_error_le (certifiedSound faithful host) h
    book null

end Savi.Store.Postgres

namespace Savi.ProtocolStore

/-! ### The trace an actor executes over the protocol's checked queries

Every actor strategy, run through `runMoveWith` over a backend that meets
`ProtocolSqlContract`, executes a certified trace, and the number of tickets
the backend has drawn identifies the raw ticket of each eligible commitment.
The statistical bounds apply to every strategy whose execution satisfies the
stated source, entropy and scientific hypotheses. -/

open Savi.Protocol Savi.Store

variable {Ω : Type*} {O : Type} {m : Type → Type} [Monad m] [MonadExcept Store.Error m]
  [TicketSource m] {B : Storage m Store.Error} {sql : ProtocolSqlBackend m} {A : Authority O}
  {codec : OutcomeCodec O} {tables : B.State → Tables O} {entropy : B.State → Entropy}

/-- The trusted environment of an execution over a backend of the protocol's checked
queries: a function computing a run of each program, the database each path starts from,
the source schedule and the raw tape. The store and the journal of the initial database
have the invariant of the protocol and hold no eligible commitment, and its entropy is
the raw tape. That the backend's runs are those `exec` computes is a modeling
assumption. -/
structure SqlEnvironment (B : Storage m Store.Error) (sql : ProtocolSqlBackend m)
    (A : Authority O) (tables : B.State → Tables O) (entropy : B.State → Entropy)
    (Ω : Type*) where
  /-- The result of a program and the state it leaves. -/
  exec : {α : Type} → m α → B.State → Except Store.Error α × B.State
  /-- What `exec` computes is a run of the program. -/
  runs : ∀ {α : Type} (x : m α) (d : B.State), B.Runs x d (exec x d).1 (exec x d).2
  /-- The database a path starts from. -/
  initial : Ω → B.State
  /-- The initial store and journal have the invariant of the protocol. -/
  invariant : ∀ ω, (stateOf B sql A tables (initial ω)).Invariant A
  /-- The initial store holds no eligible commitment. -/
  unenrolled : ∀ ω i, committedEnrollments (B.view (initial ω)) i = []
  /-- The turn at each time, given the public transcript. -/
  schedule : ℕ → Ω → Transcript → Turn O
  /-- The raw tape. -/
  raw : ℕ → Ω → Ticket
  /-- The initial database draws from the raw tape. -/
  tape : ∀ ω k, (entropy (initial ω)).raw k = raw k ω

/-- The state of an execution: the database and the public transcript, most recent
observation first. Only the transcript is passed to the strategy. -/
structure SqlInteraction (B : Storage m Store.Error) where
  /-- The database. -/
  state : B.State
  /-- The transcript. -/
  history : Transcript := []

/-- What a move adds to the transcript: an actor's move with its reply or its refusal, a
failure that is no refusal as a pass, and a source event that returned. -/
private def observed (move : Move O) (result : Except Store.Error Reply)
    (history : Transcript) : Transcript :=
  match move, result with
  | .actor a, .ok r => .result a (.ok r) :: history
  | .actor a, .error e =>
    (match refusal? e with
      | some r => .result a (.error r)
      | none => .pass) :: history
  | .trusted (.offer u data), .ok _ => .offered ⟨u, data⟩ :: history
  | .trusted (.release u), .ok _ => .released u :: history
  | _, _ => history

private def attempt (E : SqlEnvironment B sql A tables entropy Ω) (codec : OutcomeCodec O)
    (w : SqlInteraction B) (move : Move O) : SqlInteraction B :=
  let out := E.exec (runMoveWith sql A codec move) w.state
  ⟨out.2, observed move out.1 w.history⟩

private def advance (E : SqlEnvironment B sql A tables entropy Ω) (codec : OutcomeCodec O)
    (w : SqlInteraction B) (actor : ActorStrategy) : Turn O → SqlInteraction B
  | .actor =>
    match actor w.history with
    | none => { w with history := .pass :: w.history }
    | some a => attempt E codec w (.actor a)
  | .source a => attempt E codec w (.trusted a)
  | .resume i => { w with state := (E.exec (resumeWith sql.toSqlBackend A.host i) w.state).2 }

/-- Execute a finite number of turns: each move is one `runMoveWith` on the database the
last turn left, with the entropy that turn left. The contract does not state the entropy
after a rollback: a refused or failed move keeps the tickets it drew consumed when the runs
`exec` computes do. -/
def runSqlStrategy (E : SqlEnvironment B sql A tables entropy Ω) (codec : OutcomeCodec O)
    (actor : ActorStrategy) (ω : Ω) : ℕ → SqlInteraction B
  | 0 => ⟨E.initial ω, []⟩
  | t + 1 =>
    let w := runSqlStrategy E codec actor ω t
    advance E codec w actor (E.schedule t ω w.history)

/-- The protocol states the databases of the execution hold. -/
def execSqlTrace (E : SqlEnvironment B sql A tables entropy Ω) (codec : OutcomeCodec O)
    (actor : ActorStrategy) (t : ℕ) (ω : Ω) :
    ProtocolState O (sessionStorage B sql.toSqlBackend A.host) :=
  stateOf B sql A tables (runSqlStrategy E codec actor ω t).state

/-- The number of tickets drawn just before the first state containing the commitment. -/
noncomputable def sqlDrawIndex (E : SqlEnvironment B sql A tables entropy Ω) (codec : OutcomeCodec O)
    (actor : ActorStrategy) (id : Ω → StudyId) (n : ℕ) (ω : Ω) : Option ℕ :=
  (firstCommit (execSqlTrace E codec actor) id n ω).map fun t =>
    (entropy (runSqlStrategy E codec actor ω (t - 1)).state).drawn

private theorem attempted (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) {d : B.State}
    (hinv : (stateOf B sql A tables d).Invariant A) (move : Move O) :
    (stateOf B sql A tables (E.exec (runMoveWith sql A codec move) d).2 =
          stateOf B sql A tables d ∧
        ∀ reply, (E.exec (runMoveWith sql A codec move) d).1 ≠ .ok reply) ∨
      ∃ r, ProtocolStep A (stateOf B sql A tables d) move r
          (stateOf B sql A tables (E.exec (runMoveWith sql A codec move) d).2) ∧
        (∀ b, (E.exec (runMoveWith sql A codec move) d).1 = .ok b → b = r) ∧
        ∀ i u idx data, move = .actor (.requestEnrollment i u idx data) →
          ∃ e, r = .enrolled e ∧ e.ticket = (entropy d).raw (entropy d).drawn := by
  have hrun := E.runs (runMoveWith sql A codec move) d
  by_cases hreq : ∃ i u idx data, move = .actor (.requestEnrollment i u idx data)
  · obtain ⟨i, u, idx, data, rfl⟩ := hreq
    rcases C.runMove_enroll_ticket hinv hrun with same | ⟨e, step, ht, reply⟩
    · exact Or.inl same
    · exact Or.inr ⟨.enrolled e, step, reply, fun _ _ _ _ _ => ⟨e, rfl, ht⟩⟩
  · rcases C.runMove_sound hinv hrun with same | ⟨r, step, reply⟩
    · exact Or.inl same
    · exact Or.inr ⟨r, step, reply, fun i u idx data h => absurd ⟨i, u, idx, data, h⟩ hreq⟩

private theorem advances (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (w : SqlInteraction B)
    (hinv : (stateOf B sql A tables w.state).Invariant A) (actor : ActorStrategy)
    (turn : Turn O) :
    stateOf B sql A tables (advance E codec w actor turn).state =
        stateOf B sql A tables w.state ∨
      ∃ move r, ProtocolStep A (stateOf B sql A tables w.state) move r
          (stateOf B sql A tables (advance E codec w actor turn).state) ∧
        (∀ a, move = .actor a → turn = .actor ∧ actor w.history = some a) ∧
        ∀ i u idx data, move = .actor (.requestEnrollment i u idx data) →
          ∃ e, r = .enrolled e ∧ e.ticket = (entropy w.state).raw (entropy w.state).drawn := by
  cases turn with
  | actor =>
    simp only [advance]
    split
    · exact Or.inl rfl
    · rename_i a act
      rcases attempted C E hinv (.actor a) with ⟨same, -⟩ | ⟨r, step, -, ht⟩
      · exact Or.inl same
      · exact Or.inr ⟨.actor a, r, step, fun _ h => by cases h; exact ⟨trivial, act⟩, ht⟩
  | source a =>
    rcases attempted C E hinv (.trusted a) with ⟨same, -⟩ | ⟨r, step, -, ht⟩
    · exact Or.inl same
    · exact Or.inr ⟨.trusted a, r, step, (fun _ h => nomatch h), ht⟩
  | resume i => exact Or.inl (C.resume_keeps (E.runs _ _))

private theorem advance_raw (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (w : SqlInteraction B)
    (actor : ActorStrategy) (turn : Turn O) :
    (entropy (advance E codec w actor turn).state).raw = (entropy w.state).raw := by
  cases turn with
  | actor =>
    simp only [advance]
    split
    · rfl
    · exact C.rawFixed _ _ _ _ (E.runs _ _)
  | source a => exact C.rawFixed _ _ _ _ (E.runs _ _)
  | resume i => exact C.rawFixed _ _ _ _ (E.runs _ _)

private theorem run_invariant (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) (ω : Ω) (t : ℕ) :
    (stateOf B sql A tables (runSqlStrategy E codec actor ω t).state).Invariant A := by
  induction t with
  | zero => exact E.invariant ω
  | succ t ih =>
    rcases advances C E _ ih actor (E.schedule t ω (runSqlStrategy E codec actor ω t).history)
      with same | ⟨_, _, step, -⟩
    · exact same ▸ ih
    · exact (step.sound (C.toSqlContract.sessionSound A.host) ih).1

private theorem run_raw (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) (ω : Ω) (t : ℕ) :
    (entropy (runSqlStrategy E codec actor ω t).state).raw = (entropy (E.initial ω)).raw := by
  induction t with
  | zero => rfl
  | succ t ih => exact (advance_raw C E _ actor _).trans ih

/-- Every strategy, including one that stops or repeatedly requests refused moves,
executes a certified trace over a backend that meets the contract. -/
theorem execSqlTrace_protocolTrace (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) :
    ProtocolTrace A (sessionStorage B sql.toSqlBackend A.host) (execSqlTrace E codec actor) := by
  refine ⟨E.invariant, fun t ω => ?_⟩
  rcases advances C E _ (run_invariant C E actor ω t) actor
    (E.schedule t ω (runSqlStrategy E codec actor ω t).history) with same | ⟨move, r, step, -⟩
  · exact Or.inl same
  · exact Or.inr ⟨move, r, step⟩

/-- A scheduled actor move whose `runMoveWith` returns a reply is a protocol step with
that reply from the state of the database to the state of the database the run leaves,
and the transcript records the move with the reply. -/
theorem runSqlStrategy_actor_call (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) {ω : Ω} {t : ℕ}
    {move : ActorMove} {reply : Reply}
    (turn : E.schedule t ω (runSqlStrategy E codec actor ω t).history = .actor)
    (act : actor (runSqlStrategy E codec actor ω t).history = some move)
    (ok : (E.exec (runMoveWith sql A codec (.actor move))
      (runSqlStrategy E codec actor ω t).state).1 = .ok reply) :
    ProtocolStep A (execSqlTrace E codec actor t ω) (.actor move) reply
      (execSqlTrace E codec actor (t + 1) ω) ∧
    (runSqlStrategy E codec actor ω (t + 1)).state =
      (E.exec (runMoveWith sql A codec (.actor move)) (runSqlStrategy E codec actor ω t).state).2 ∧
    (runSqlStrategy E codec actor ω (t + 1)).history =
      .result move (.ok reply) :: (runSqlStrategy E codec actor ω t).history := by
  have next : runSqlStrategy E codec actor ω (t + 1) =
      attempt E codec (runSqlStrategy E codec actor ω t) (.actor move) := by
    simp only [runSqlStrategy, turn, advance, act]
  refine ⟨?_, by rw [next]; rfl, by rw [next]; simp only [attempt, ok, observed]⟩
  rcases attempted C E (run_invariant C E actor ω t) (.actor move) with
    ⟨-, none⟩ | ⟨r, step, same, -⟩
  · exact absurd ok (none reply)
  · have eq : execSqlTrace E codec actor (t + 1) ω =
        stateOf B sql A tables (E.exec (runMoveWith sql A codec (.actor move))
          (runSqlStrategy E codec actor ω t).state).2 := by
      rw [execSqlTrace, next]; rfl
    rw [eq, same reply ok]
    exact step

private theorem result_in_advance (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (w : SqlInteraction B)
    (hinv : (stateOf B sql A tables w.state).Invariant A) (actor : ActorStrategy)
    (turn : Turn O) {a : ActorMove} {r : Reply}
    (mem : .result a (.ok r) ∈ (advance E codec w actor turn).history) :
    .result a (.ok r) ∈ w.history ∨
      ProtocolStep A (stateOf B sql A tables w.state) (.actor a) r
        (stateOf B sql A tables (advance E codec w actor turn).state) := by
  cases turn with
  | actor =>
    simp only [advance] at mem ⊢
    split at mem
    · exact Or.inl ((List.mem_cons.mp mem).resolve_left (by simp))
    · rename_i a' act
      change _ ∈ observed (.actor a')
        (E.exec (runMoveWith sql A codec (.actor a')) w.state).1 w.history at mem
      cases ok : (E.exec (runMoveWith sql A codec (.actor a')) w.state).1 with
      | error e =>
        rw [ok] at mem
        refine Or.inl ((List.mem_cons.mp mem).resolve_left fun eq => ?_)
        split at eq <;> cases eq
      | ok b =>
        rw [ok] at mem
        rcases List.mem_cons.mp mem with eq | old
        · cases eq
          rcases attempted C E hinv (.actor a) with ⟨-, none⟩ | ⟨r', step, same, -⟩
          · exact absurd ok (none r)
          · exact Or.inr (same r ok ▸ step)
        · exact Or.inl old
  | source a =>
    refine Or.inl ?_
    simp only [advance, attempt, observed] at mem
    split at mem <;> simp_all only [List.mem_cons, reduceCtorEq, false_or]
  | resume i => exact Or.inl mem

/-- A status reply with a receipt anywhere in the transcript of an execution over a
backend that meets the contract puts the path in the rejection event of its study, also
after later refusals, failures and read-only turns. -/
theorem runSqlStrategy_receipt_mem_protocolRejections
    (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) (id : Ω → StudyId)
    {ω : Ω} {t : ℕ} {move : ActorMove} {status : Status} {ev : Option Evaluation}
    {c : Receipt}
    (mem : .result move (.ok (.status (id ω) status ev (some c))) ∈
      (runSqlStrategy E codec actor ω t).history) :
    ω ∈ protocolRejections A (execSqlTrace E codec actor) id := by
  induction t with
  | zero => exact False.elim (List.not_mem_nil mem)
  | succ t ih =>
    rcases result_in_advance C E _ (run_invariant C E actor ω t) actor
      (E.schedule t ω (runSqlStrategy E codec actor ω t).history) mem with old | step
    · exact ih old
    · exact Or.inr ⟨t, .actor move, status, ev, c, step⟩

/-- Each newly committed position comes from a scheduled request for this study. Its
ticket is the raw ticket at the number of tickets drawn immediately before that request. -/
theorem execSqlTrace_commitment (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    {ω : Ω} {t n : ℕ} {i : StudyId}
    (le : (committedEnrollments (stores (execSqlTrace E codec actor) t ω) i).length ≤ n)
    (lt : n < (committedEnrollments (stores (execSqlTrace E codec actor) (t + 1) ω) i).length) :
    E.schedule t ω (runSqlStrategy E codec actor ω t).history = .actor ∧
    (∃ u idx data, actor (runSqlStrategy E codec actor ω t).history =
      some (.requestEnrollment i u idx data)) ∧
    (committedEnrollments (stores (execSqlTrace E codec actor) (t + 1) ω) i)[n].ticket =
      E.raw (entropy (runSqlStrategy E codec actor ω t).state).drawn ω := by
  have hinv := run_invariant C E actor ω t
  rcases advances C E _ hinv actor (E.schedule t ω (runSqlStrategy E codec actor ω t).history)
    with same | ⟨move, r, step, chosen, ticket⟩
  · have eq : stores (execSqlTrace E codec actor) (t + 1) ω =
        stores (execSqlTrace E codec actor) t ω := congrArg ProtocolState.store same
    rw [eq] at lt
    exact absurd lt (Nat.not_lt.mpr le)
  · obtain ⟨u, idx, data, rfl, rfl⟩ :=
      step.commitment (C.toSqlContract.sessionSound A.host) hinv le (List.getElem?_eq_getElem lt)
    obtain ⟨turn, act⟩ := chosen _ rfl
    obtain ⟨e, he, ht⟩ := ticket _ _ _ _ rfl
    cases he
    exact ⟨turn, ⟨u, idx, data, act⟩, by rw [ht, run_raw C E actor ω t, E.tape]⟩

/-- For every actor strategy the number of tickets drawn identifies the raw ticket of
each eligible commitment. Other studies, refusals, rolled-back moves, identifiers,
excluded units and gaps need no separate counting rule. -/
theorem execSqlTrace_fromTape (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy) (id : Ω → StudyId) :
    FromTape (execSqlTrace E codec actor) id (sqlDrawIndex E codec actor id) E.raw := by
  classical
  intro n ω
  unfold committed sqlDrawIndex firstCommit
  split
  · rename_i h
    have lt := Nat.find_spec h
    have min := fun k => @Nat.find_min _ _ h k
    generalize Nat.find h = t at lt min ⊢
    cases t with
    | zero =>
      have empty : stores (execSqlTrace E codec actor) 0 ω = B.view (E.initial ω) := rfl
      rw [empty, E.unenrolled] at lt
      exact absurd lt (Nat.not_lt_zero n)
    | succ t =>
      have le := Nat.le_of_not_lt (min t (Nat.lt_succ_self t))
      rw [Option.bind_some, Option.map_some, List.getElem?_eq_getElem lt, Option.map_some]
      exact congrArg some (execSqlTrace_commitment C E actor le lt).2.2
  · rfl

open MeasureTheory

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ mΩ} {id : Ω → StudyId} {spec : StudySpec}
  {N : Nature Ω O} {rules : List (List Input → ℚ)}
  {j : Registration O mΩ} {ι : Type*} [Countable ι] {jobs : ι → Registration O mΩ}
  {b : ErrorBudget}

/-- Componentwise anytime control under the stated hypotheses on the trace executed over
the checked queries. -/
theorem certified_anytime_typeI_le (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SourceModel (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules)
    (null : ∀ rule ∈ rules, EFactorNull μ F (efactorSeqOf spec
      (fun n ω => rule (prefixOf (committedInputs A (execSqlTrace E codec actor) id spec N) n ω))
      (committedInputs A (execSqlTrace E codec actor) id spec N))) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr null

/-- Scored anytime control under the stated hypotheses on the trace executed over the
checked queries. -/
theorem certified_anytime_typeI_le_score (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SourceModel (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .scored)
    (null : ScoreNull μ F spec (Protocol.score A (execSqlTrace E codec actor) id spec N none)) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_score (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr hd null

/-- Paired anytime control under the stated hypotheses on the trace executed over the
checked queries. -/
theorem certified_anytime_typeI_le_paired (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SourceModel (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .paired)
    (null : ScoreNull μ F spec (difference A (execSqlTrace E codec actor) id spec N)) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_paired (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr hd null

/-- Direct e-factor control under the stated hypotheses on the trace executed over the
checked queries. -/
theorem certified_anytime_typeI_le_direct (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SourceModel (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .direct)
    (null : EFactorNull μ F fun n ω =>
      (A.host.valuation.value (outcome (execSqlTrace E codec actor) id N n ω none) : ℝ)) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_direct (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr hd null

/-- Randomized assignment control under the stated hypotheses on the trace executed over
the checked queries; the entropy log is the one the execution keeps. -/
theorem certified_anytime_typeI_le_assigned
    (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SUTVA (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (rand : Randomization μ F A (execSqlTrace E codec actor) id spec N
      (sqlDrawIndex E codec actor id) E.raw)
    (null : AssignedNull μ F A (execSqlTrace E codec actor) id spec N) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr hd (execSqlTrace_fromTape C E actor id)
    rand null

/-- Sharp-null assignment control under the stated hypotheses on the trace executed over
the checked queries; the entropy log is the one the execution keeps. -/
theorem certified_anytime_typeI_le_assigned_sharp
    (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (reg : RegisteredAs (execSqlTrace E codec actor) id spec)
    (src : SUTVA (execSqlTrace E codec actor) id N)
    (hr : A.host.rules? spec = some rules) (hd : spec.design = .assigned)
    (rand : Randomization μ F A (execSqlTrace E codec actor) id spec N
      (sqlDrawIndex E codec actor id) E.raw)
    (null : SharpNull F A (execSqlTrace E codec actor) id spec N) :
    μ (protocolRejections A (execSqlTrace E codec actor) id) ≤ ENNReal.ofReal spec.alpha :=
  Protocol.certified_anytime_typeI_le_assigned_sharp (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) reg src hr hd (execSqlTrace_fromTape C E actor id)
    rand null

/-- Conditional control at registration under the stated hypotheses on the trace executed
over the checked queries. -/
theorem certified_anytime_typeI_le_cond (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (null : j.Null A (execSqlTrace E codec actor) μ) :
    μ (j.truth ∩ j.rejections A (execSqlTrace E codec actor)) ≤
      ∫⁻ ω in j.truth, ENNReal.ofReal (j.level ω) ∂μ :=
  Protocol.certified_anytime_typeI_le_cond (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) null

/-- The account bounds the lower integral of the false-rejection count on the trace
executed over the checked queries. -/
theorem certified_expected_falseRejections_le
    (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (book : Portfolio (execSqlTrace E codec actor) jobs b)
    (null : ∀ i, (jobs i).Null A (execSqlTrace E codec actor) μ) :
    ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections A (execSqlTrace E codec actor)).indicator
      (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_expected_falseRejections_le (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) book null

/-- Familywise error control under the stated hypotheses on the trace executed over the
checked queries. -/
theorem certified_familywise_error_le (C : ProtocolSqlContract B sql codec tables entropy)
    (E : SqlEnvironment B sql A tables entropy Ω) (actor : ActorStrategy)
    (book : Portfolio (execSqlTrace E codec actor) jobs b)
    (null : ∀ i, (jobs i).Null A (execSqlTrace E codec actor) μ) :
    μ (⋃ i, (jobs i).truth ∩ (jobs i).rejections A (execSqlTrace E codec actor)) ≤
      ENNReal.ofReal b.bound :=
  Protocol.certified_familywise_error_le (C.toSqlContract.sessionSound A.host)
    (execSqlTrace_protocolTrace C E actor) book null

end Savi.ProtocolStore
