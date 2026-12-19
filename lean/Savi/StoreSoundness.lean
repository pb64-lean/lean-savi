import Savi.Soundness
import Savi.ProtocolSoundness
import Savi.Store

/-!
# Soundness of traces of the PostgreSQL runtime

The bounds of `Savi.Soundness` on the stores of a trace of the PostgreSQL
runtime, under the obligations of `Savi.Store.Postgres.Faithful`.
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
    (null : EFactorNull μ F fun n ω => (A.host.valuation.value (outcome states id N n ω none) : ℝ)) :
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

/-- Expected false rejection bound for a faithful PostgreSQL backend. -/
theorem certified_expected_falseRejections_le (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ)
    (meas : ∀ i, MeasurableSet ((jobs i).rejections A states)) :
    ∫⁻ ω, ∑' i, ((jobs i).truth ∩ (jobs i).rejections A states).indicator
      (1 : Ω → ENNReal) ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_expected_falseRejections_le (certifiedSound faithful host) h
    book null meas

/-- Familywise error control for a faithful PostgreSQL backend. -/
theorem certified_familywise_error_le (faithful : Faithful B env)
    (host : env.host = A.host) (h : ProtocolTrace A B states)
    (book : Portfolio states jobs b) (null : ∀ i, (jobs i).Null A states μ) :
    μ (⋃ i, (jobs i).truth ∩ (jobs i).rejections A states) ≤ ENNReal.ofReal b.bound :=
  Protocol.certified_familywise_error_le (certifiedSound faithful host) h
    book null

end Savi.Store.Postgres
