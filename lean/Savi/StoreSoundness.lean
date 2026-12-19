import Savi.Soundness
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
