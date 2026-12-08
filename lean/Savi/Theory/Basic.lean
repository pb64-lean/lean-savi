import Savi.Spec.Study
import Savi.Spec.Evaluate
import Savi.Spec.Assign
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Definitions of the theory layer

The nulls as named modeling assumptions, assignment exogeneity, the e-factor
and wealth processes the guarantees are stated on, their connection to the
core mathematics evaluated over an accepted prefix, the first crossing index,
and the constants of the power and exhaustion bounds. Processes are
real-valued; the core functions on exact rationals enter through the cast to
the reals.

Time indexing throughout: unit `n + 1` is the `(n + 1)`-th admitted unit, its
e-factor `E (n + 1)` is measurable at time `n + 1`, its stake `Λ n` is
measurable at time `n` (predictable), and the null conditions `E (n + 1)` on
the past `F n`. Index `0` of a process is unused.
-/

open MeasureTheory

noncomputable section

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The two arms form a finite type. -/
instance Arm.instFintype : Fintype Arm :=
  ⟨{.baseline, .candidate}, fun a => by cases a <;> simp⟩

/-- Arms carry the discrete σ-algebra: every set of arms is measurable. -/
instance Arm.instMeasurableSpace : MeasurableSpace Arm := ⊤

/-- Inputs carry the discrete σ-algebra: every set of inputs is measurable,
so that an input process is measurable exactly when its level sets are. -/
instance Input.instMeasurableSpace : MeasurableSpace Input := ⊤

/-- Inputs are countable: an input is determined by its constructor, its
rationals and its arm. `Countable` is a proposition, so the toolchain
registers the instance as a theorem and the axiom checks enumerate it. -/
instance Input.instCountable : Countable Input :=
  Function.Injective.countable (f := fun i : Input => match i with
    | .direct e => ((0 : ℕ), e, (0 : ℚ), Arm.baseline)
    | .scored d => (1, d, 0, .baseline)
    | .paired d => (2, d, 0, .baseline)
    | .assigned a p d => (3, p, d, a)) fun a b h => by
    cases a <;> cases b <;> simp_all

/-- The null for e-factor sequences: the e-factor of every admitted unit is
nonnegative, bounded, measurable at the unit's admission, and has conditional
expectation given the past at most one. Nonnegativity and measurability at
admission are what make the wealth a supermartingale, and boundedness is what
makes the wealth integrable; for bet factors both hold by construction, and
for a direct design they are modeling assumptions on the host's e-factors,
under which a host e-factor that is integrable but unbounded is excluded;
of a direct design's stored e-factors nonnegativity is checked by
`scoresBounded` (`sql/queries/check_scores_bounded.sql`), since the runtime
refuses a negative e-factor at `score`, so it is assumed only of the
e-factors not yet stored. The
`null` field carries content on a finite measure, where a bounded measurable
e-factor is integrable; the conditional expectation of a non-integrable
function is `0`, so on an infinite measure the field can hold trivially, and
every theorem drawn from the null assumes a finite or probability measure. -/
structure EFactorNull (μ : Measure Ω) (F : Filtration ℕ mΩ) (E : ℕ → Ω → ℝ) : Prop where
  /-- Every e-factor is nonnegative. -/
  nonneg : ∀ n ω, 0 ≤ E (n + 1) ω
  /-- Every e-factor is bounded above. -/
  bounded : ∀ n, ∃ C : ℝ, ∀ ω, E (n + 1) ω ≤ C
  /-- The e-factor of unit `n + 1` is measurable at time `n + 1`. -/
  stronglyMeasurable : ∀ n, StronglyMeasurable[F (n + 1)] (E (n + 1))
  /-- The conditional expectation of the e-factor of unit `n + 1` given the
  past `F n` is at most one. -/
  null : ∀ n, μ[E (n + 1) | F n] ≤ᵐ[μ] fun _ => (1 : ℝ)

/-- Under the e-factor null on a finite measure, every e-factor is integrable. -/
theorem EFactorNull.integrable {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (h : EFactorNull μ F E) (n : ℕ) : Integrable (E (n + 1)) μ := by
  obtain ⟨C, hC⟩ := h.bounded n
  refine Integrable.of_bound ((h.stronglyMeasurable n).mono (F.le _)).aestronglyMeasurable C
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg n ω)]
  exact hC ω

/-- The null for score designs: the score of every admitted unit is measurable
at the unit's admission, and the conditional mean given the past of its
clipped score is at most the margin. The inequality carries content on a
finite measure, where the bounded clipped score is integrable, as under
`EFactorNull`. -/
structure ScoreNull (μ : Measure Ω) (F : Filtration ℕ mΩ) (s : StudySpec) (D : ℕ → Ω → ℚ) :
    Prop where
  /-- The score of unit `n + 1` is measurable at time `n + 1`. -/
  measurable : ∀ n, Measurable[F (n + 1)] (D (n + 1))
  /-- The conditional mean of the clipped score of unit `n + 1` given the past
  `F n` is at most the margin. -/
  null : ∀ n, μ[fun ω => ((clip s.bound (D (n + 1) ω) : ℚ) : ℝ) | F n] ≤ᵐ[μ]
    fun _ => (s.margin : ℝ)

/-- The null for the assigned design, on both arms' scores of every unit: the
candidate arm's score `Yc` and the baseline arm's score `Yb` of every admitted
unit are measurable at the unit's admission, and the conditional mean given
the past of the candidate arm's clipped score minus the baseline arm's clipped
score is at most the margin. Only the observed arm's score is ever stored;
the other is the modeling assumption's. The inequality carries content on a
finite measure, as under `EFactorNull`. -/
structure CounterfactualNull (μ : Measure Ω) (F : Filtration ℕ mΩ) (s : StudySpec)
    (Yc Yb : ℕ → Ω → ℚ) : Prop where
  /-- The candidate arm's score of unit `n + 1` is measurable at time `n + 1`. -/
  candidate_measurable : ∀ n, Measurable[F (n + 1)] (Yc (n + 1))
  /-- The baseline arm's score of unit `n + 1` is measurable at time `n + 1`. -/
  baseline_measurable : ∀ n, Measurable[F (n + 1)] (Yb (n + 1))
  /-- The conditional mean given the past `F n` of the candidate arm's clipped
  score minus the baseline arm's clipped score of unit `n + 1` is at most the
  margin. -/
  null : ∀ n, μ[fun ω => ((clip s.bound (Yc (n + 1) ω) - clip s.bound (Yb (n + 1) ω) : ℚ) : ℝ)
    | F n] ≤ᵐ[μ] fun _ => (s.margin : ℝ)

/-- The σ-algebra of the past `F n` together with both arms' scores of unit
`n + 1`. -/
abbrev pastAndScores (F : Filtration ℕ mΩ) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ) : MeasurableSpace Ω :=
  F n ⊔ MeasurableSpace.comap (Yc (n + 1)) inferInstance ⊔
    MeasurableSpace.comap (Yb (n + 1)) inferInstance

/-- The indicator of the candidate arm being assigned to unit `n`. -/
def candidateIndicator (A : ℕ → Ω → Arm) (n : ℕ) : Ω → ℝ :=
  {ω | A n ω = .candidate}.indicator 1

/-- Under exogenous assignment, the propensity recorded at step `n` is
measurable at time `n` and the arm of unit `n + 1` is measurable at time
`n + 1`. The past together with both arms' scores of unit `n + 1` forms a
sub-σ-algebra of the ambient one. Conditional on that sub-σ-algebra, the
candidate arm is assigned with the recorded propensity.
It is a modeling assumption on the host's entropy, delivered by a
ticket drawn fresh at enrollment, independent of the past and of the unit's
outcomes, through `armOf` (`armOf_candidate_count`):
`AssignmentExogenous_of_uniformTickets` derives it from uniform tickets
(`UniformTickets`) and arms decided by `armOf` with propensities on the
ticket grid. The ticket and the arm of unit `n + 1` enter the filtration at
time `n + 1` and not at time `n`: under a positive floor on the propensity,
the `exogenous` field excludes an arm of unit `n + 1` measurable at time `n`
(`Theory.assignmentExogenous_not_predictable`), hence a ticket measurable at
time `n` (`Theory.assignmentExogenous_not_of_ticket_predictable`). The host
must establish exogeneity for the process in admission order; recording a
ticket before scoring does not establish that conditional probability. -/
structure AssignmentExogenous (μ : Measure Ω) (F : Filtration ℕ mΩ) (A : ℕ → Ω → Arm)
    (P : ℕ → Ω → ℚ) (Yc Yb : ℕ → Ω → ℚ) : Prop where
  /-- The propensity recorded at step `n` is measurable at time `n`. -/
  propensity_measurable : ∀ n, Measurable[F n] (P n)
  /-- The arm of unit `n + 1` is measurable at time `n + 1`. -/
  arm_measurable : ∀ n, Measurable[F (n + 1)] (A (n + 1))
  /-- The σ-algebra used to condition on the past and both arms' scores is
  contained in the ambient σ-algebra. -/
  scores_le : ∀ n, pastAndScores F Yc Yb n ≤ mΩ
  /-- Given the past and both arms' scores of unit `n + 1`, the candidate arm
  is assigned with conditional probability the recorded propensity. -/
  exogenous : ∀ n, μ[candidateIndicator A (n + 1) | pastAndScores F Yc Yb n] =ᵐ[μ]
    fun ω => (P n ω : ℝ)

/-- The betting e-factor sequence of a score design with the predictable
stake process `Λ`: the e-factor of unit `n` bets the stake `Λ (n - 1)`, fixed
after `n - 1` admissions, on the score `D n`. Index `0` is unused. -/
def efactorSeq (s : StudySpec) (Λ : ℕ → Ω → ℚ) (D : ℕ → Ω → ℚ) : ℕ → Ω → ℝ :=
  fun n ω => ((betFactor s.bound s.margin (Λ (n - 1) ω) (D n ω) : ℚ) : ℝ)

/-- The input process of a scored design from the score process `D`: the
scored input of unit `n` carries `D n`. -/
def scoredInputs (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) : Input := .scored (D n ω)

/-- The input process of a paired design from the score process `D`, the
candidate outcome's score minus the baseline outcome's: the paired input of
unit `n` carries `D n`. -/
def pairedInputs (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) : Input := .paired (D n ω)

/-- The input process of a direct design from the host's e-factor process
`E`: the direct input of unit `n` carries `E n`. -/
def directInputs (E : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) : Input := .direct (E n ω)

/-- The e-factor sequence of the input process `X` with the predictable stake
process `Λ`: the e-factor of unit `n` is the e-factor of its input `X n` at
the stake `Λ (n - 1)`, fixed after `n - 1` admissions. Index `0` is unused.
The betting sequence of a score design and the e-factor sequence of the
assigned design are its instances at their input processes. -/
def efactorSeqOf (s : StudySpec) (Λ : ℕ → Ω → ℚ) (X : ℕ → Ω → Input) : ℕ → Ω → ℝ :=
  fun n ω => ((s.efactor (Λ (n - 1) ω) (X n ω) : ℚ) : ℝ)

/-- The score of the observed arm of unit `n`: the candidate arm's score when
the candidate arm is assigned, the baseline arm's otherwise. -/
def observedScore (A : ℕ → Ω → Arm) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) : ℚ :=
  if A n ω = .candidate then Yc n ω else Yb n ω

/-- The e-factor sequence of the assigned design with the predictable stake
process `Λ`: the e-factor of unit `n` is the core e-factor of the assigned
input with the arm `A n`, the propensity `P (n - 1)` recorded at enrollment
and the observed score `D n`, at the stake `Λ (n - 1)`. Index `0` is
unused. -/
def assignedEfactorSeq (s : StudySpec) (Λ : ℕ → Ω → ℚ) (A : ℕ → Ω → Arm) (P : ℕ → Ω → ℚ)
    (D : ℕ → Ω → ℚ) : ℕ → Ω → ℝ :=
  fun n ω =>
    ((efactor s.bound s.margin (Λ (n - 1) ω) (.assigned (A n ω) (P (n - 1) ω) (D n ω)) : ℚ) : ℝ)

/-- The input process of the assigned design: the input of unit `n` carries
the assigned arm `A n`, the propensity `P (n - 1)` recorded at enrollment and
the score `D n` of the observed outcome. -/
def assignedInputs (A : ℕ → Ω → Arm) (P : ℕ → Ω → ℚ) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) : Input :=
  .assigned (A n ω) (P (n - 1) ω) (D n ω)

/-- The wealth after `n` admissions of a component with the e-factor sequence
`E`: the product of the e-factors of the first `n` units. -/
def wealth (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ Finset.range n, E (i + 1) ω

/-- The mean over the components `components`, stakes or stake rules, of the
processes `W`, one process per component. -/
def mixture {ι : Type*} (components : List ι) (W : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (components.map fun i => W i n ω).sum / components.length

/-- The evidence process of a score design under the constant grid of the
study: the mean over the stake components of the wealth of the component at
its constant stake. -/
def evidenceProcess (s : StudySpec) (D : ℕ → Ω → ℚ) : ℕ → Ω → ℝ :=
  mixture s.stakes.components fun stake => wealth (efactorSeq s (fun _ _ => stake) D)

/-- The evidence process of the input process `X` under the constant grid of
the study: the mean over the stake components of the wealth of the component
at its constant stake. The evidence process of a score design is its instance
at the scored inputs. -/
def evidenceProcessOf (s : StudySpec) (X : ℕ → Ω → Input) : ℕ → Ω → ℝ :=
  mixture s.stakes.components fun stake => wealth (efactorSeqOf s (fun _ _ => stake) X)

/-- The accepted prefix of length `n` of the input process `X`: the inputs of
the first `n` admitted units, in admission order. -/
def prefixOf (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) : List Input :=
  (List.range n).map fun i => X (i + 1) ω

/-- The accepted prefix of length `n` of a score design: the scored inputs of
the first `n` admitted units, in admission order. -/
def prefixInputs (D : ℕ → Ω → ℚ) : ℕ → Ω → List Input := prefixOf (scoredInputs D)

/-- The rejection threshold `1 / alpha` as a real number. -/
def StudySpec.threshold (s : StudySpec) : ℝ := 1 / (s.alpha : ℝ)

/-- The first crossing index: the least prefix length at most `maxAdmitted`
at which the evidence reaches the rejection threshold, and `maxAdmitted` when
there is none. It counts a crossing below `minAdmitted`, at which the study
cannot yet reject, so it is the first crossing of the evidence and not the
first rejection index. -/
def crossingIndex (s : StudySpec) (D : ℕ → Ω → ℚ) : Ω → ℕ :=
  hittingBtwn (evidenceProcess s D) (Set.Ici s.threshold) 0 s.maxAdmitted

/-- The growth rate of the log-wealth of the component with stake `stake`
under conditional drift `δ`: the lower bound `stake · (δ - margin) /
(bound + margin) - stake ^ 2` on the conditional mean of one log-wealth
increment. -/
def growthRate (s : StudySpec) (δ : ℝ) (stake : ℚ) : ℝ :=
  (stake : ℝ) * (δ - s.margin) / (s.bound + s.margin) - (stake : ℝ) ^ 2

/-- The Wald-type bound on the expected first crossing index under
conditional drift `δ`, through the component with stake `stake`: the log of
the number of components over `alpha`, plus the log of the largest e-factor
`1 + stake`, over the growth rate. -/
def waldBound (s : StudySpec) (δ : ℝ) (stake : ℚ) : ℝ :=
  (Real.log ((s.stakes.components.length : ℝ) / s.alpha) + Real.log (1 + stake)) /
    growthRate s δ stake

/-- The exponent of the exhaustion bound under conditional drift `δ`, through
the component with stake `stake`: the squared growth rate over twice the
squared width `log ((1 + stake) / (1 - stake))` of the range of one log-wealth
increment. -/
def azumaExponent (s : StudySpec) (δ : ℝ) (stake : ℚ) : ℝ :=
  growthRate s δ stake ^ 2 / (2 * Real.log ((1 + stake) / (1 - stake)) ^ 2)

/-- The outcomes on which the study rejects the null at some prefix length:
the decision on the evidence over the accepted prefix of that length of the
input process `X`, under the constant grid of the study, with the verdicts
`V` submitted at that length, is `rejectNull`. For a predictable policy the
grid has no components and the evidence over it is `0`. When `0 < s.alpha`,
the threshold is positive and the set is empty for every input and verdict
process. The rejection set under a predictable policy is
`rejectionSetWith` at the host's stake rules, of which this set is the
instance at the constant rules of the grid
(`Theory.rejectionSet_eq_rejectionSetWith`). -/
def rejectionSet (s : StudySpec) (X : ℕ → Ω → Input) (V : ℕ → Ω → List Verdict) : Set Ω :=
  {ω | ∃ n, s.decide n (s.evidence s.stakes.components (prefixOf X n ω)) (V n ω) = .rejectNull}

/-- The outcomes on which the study rejects the null at some prefix length
under stake rules: the decision on the evidence under the rules `rules` over
the accepted prefix of that length of the input process `X`, with the
verdicts `V` submitted at that length, is `rejectNull`. The rules of a
predictable policy are the host's stake rules and those of a constant grid
its constant rules (`StakePolicy.rules`). -/
def rejectionSetWith (s : StudySpec) (rules : List (List Input → ℚ)) (X : ℕ → Ω → Input)
    (V : ℕ → Ω → List Verdict) : Set Ω :=
  {ω | ∃ n, s.decide n (s.evidenceWith rules (prefixOf X n ω)) (V n ω) = .rejectNull}

/-- The number of false rejections among the studies charged to one account:
the number of studies whose null holds and which reject it at some prefix
length of their input process, the decision being on the evidence over the
constant grid of each study. A study with positive alpha registered with a
predictable policy contributes `0` to it whatever its inputs, verdicts and
null, since its rejection set under the constant grid is empty (`rejectionSet`).
The count over such studies is `falseRejectionCountWith` at their stake rules,
of which this count is the instance at the constant rules of every grid
(`Theory.falseRejectionCount_eq_falseRejectionCountWith`). Whether the null
of a study holds is the modeling assumption `NullHolds`. -/
def falseRejectionCount (studies : List StudySpec) (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (ω : Ω) : ℝ :=
  ∑ i, ({_ω | NullHolds i} ∩ rejectionSet (studies.get i) (X i) (V i)).indicator 1 ω

/-- The number of false rejections among the studies charged to one account
under stake rules: the number of studies whose null holds and which reject
it at some prefix length of their input process, the decision being on the
evidence under the stake rules `rules i` of each study, the host's rules for
a predictable policy and the constant rules of a constant grid. Whether the
null of a study holds is the modeling assumption `NullHolds`. -/
def falseRejectionCountWith (studies : List StudySpec)
    (rules : Fin studies.length → List (List Input → ℚ))
    (NullHolds : Fin studies.length → Prop)
    (X : Fin studies.length → ℕ → Ω → Input) (V : Fin studies.length → ℕ → Ω → List Verdict)
    (ω : Ω) : ℝ :=
  ∑ i, ({_ω | NullHolds i} ∩ rejectionSetWith (studies.get i) (rules i) (X i) (V i)).indicator 1 ω

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Casts of the core functions -/

/-- The clipped score, cast to the reals, is the real clip. -/
theorem clip_cast (bound x : ℚ) :
    ((clip bound x : ℚ) : ℝ) = max (-(bound : ℝ)) (min (bound : ℝ) (x : ℝ)) := by
  simp [clip, Rat.cast_max, Rat.cast_min]

/-- The bet factor, cast to the reals, is the real bet on the cast clipped
score. -/
theorem betFactor_cast (bound margin stake d : ℚ) :
    ((betFactor bound margin stake d : ℚ) : ℝ) =
      1 + (stake : ℝ) * (((clip bound d : ℚ) : ℝ) - margin) / (bound + margin) := by
  simp [betFactor]

/-- The rejection threshold `1 / alpha`, cast to the reals, is `threshold`. -/
theorem threshold_cast (s : StudySpec) : ((1 / s.alpha : ℚ) : ℝ) = s.threshold := by
  simp [StudySpec.threshold]

/-- The clipped score is at least `-bound`, as reals. -/
theorem neg_le_clip_cast (bound x : ℚ) : -(bound : ℝ) ≤ ((clip bound x : ℚ) : ℝ) := by
  rw [← Rat.cast_neg]
  exact Rat.cast_le.mpr (neg_le_clip bound x)

/-- For a nonnegative bound, the clipped score is at most `bound`, as reals. -/
theorem clip_cast_le {bound : ℚ} (h : 0 ≤ bound) (x : ℚ) : ((clip bound x : ℚ) : ℝ) ≤ bound :=
  Rat.cast_le.mpr (clip_le h x)

/-- For a nonnegative bound, the clipped score has magnitude at most `bound`,
as reals. -/
theorem abs_clip_cast_le {bound : ℚ} (h : 0 ≤ bound) (x : ℚ) :
    |((clip bound x : ℚ) : ℝ)| ≤ bound :=
  abs_le.mpr ⟨neg_le_clip_cast bound x, clip_cast_le h x⟩

/-! ### Bounds on the bet factor -/

/-- The excess of the clipped score over the margin, scaled by
`bound + margin`, lies in `[-1, 1]` when `0 ≤ margin < bound`. -/
theorem clip_sub_margin_div_mem {bound margin : ℚ} (h : 0 ≤ margin ∧ margin < bound) (d : ℚ) :
    -1 ≤ (clip bound d - margin) / (bound + margin) ∧
      (clip bound d - margin) / (bound + margin) ≤ 1 := by
  have hB : (0 : ℚ) < bound + margin := by linarith
  have h1 := neg_le_clip bound d
  have h2 := clip_le (by linarith : (0 : ℚ) ≤ bound) d
  constructor
  · rw [le_div_iff₀ hB]
    linarith
  · rw [div_le_one hB]
    linarith

/-- The bet factor is at most `1 + stake` when `0 ≤ margin < bound` and the
stake is nonnegative. -/
theorem betFactor_le_one_add {bound margin stake : ℚ} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake) (d : ℚ) : betFactor bound margin stake d ≤ 1 + stake := by
  unfold betFactor
  rw [mul_div_assoc]
  have := (clip_sub_margin_div_mem h d).2
  nlinarith

/-- The bet factor is at least `1 - stake` when `0 ≤ margin < bound` and the
stake is nonnegative. -/
theorem one_sub_le_betFactor {bound margin stake : ℚ} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake) (d : ℚ) : 1 - stake ≤ betFactor bound margin stake d := by
  unfold betFactor
  rw [mul_div_assoc]
  have := (clip_sub_margin_div_mem h d).1
  nlinarith

/-- The bet factor is at most `2` when `0 ≤ margin < bound` and the stake lies
in `[0, 1]`. -/
theorem betFactor_le_two {bound margin stake : ℚ} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (d : ℚ) : betFactor bound margin stake d ≤ 2 :=
  (betFactor_le_one_add h hs.1 d).trans (by linarith)

/-- The bet factor has magnitude at most `2` when `0 ≤ margin < bound` and the
stake lies in `[0, 1]`. -/
theorem abs_betFactor_le_two {bound margin stake : ℚ} (h : 0 ≤ margin ∧ margin < bound)
    (hs : 0 ≤ stake ∧ stake ≤ 1) (d : ℚ) : |betFactor bound margin stake d| ≤ 2 :=
  abs_le.mpr ⟨by have := betFactor_nonneg h hs d; linarith, betFactor_le_two h hs d⟩

/-! ### Bounds on the e-factor sequence -/

/-- Under `0 ≤ margin < bound` and stakes in `[0, 1]`, every e-factor of the
betting sequence is nonnegative. -/
theorem efactorSeq_nonneg {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    0 ≤ efactorSeq s Λ D n ω :=
  Rat.cast_nonneg.mpr (betFactor_nonneg h (hΛ (n - 1) ω) (D n ω))

/-- Under `0 ≤ margin < bound` and nonnegative stakes, the e-factor of unit
`n` of the betting sequence is at most `1 + Λ (n - 1)`. -/
theorem efactorSeq_le_one_add {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n ω, 0 ≤ Λ n ω) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    efactorSeq s Λ D n ω ≤ 1 + (Λ (n - 1) ω : ℝ) := by
  have := Rat.cast_le (K := ℝ).mpr (betFactor_le_one_add h (hΛ (n - 1) ω) (D n ω))
  simpa [efactorSeq] using this

/-- Under `0 ≤ margin < bound` and nonnegative stakes, the e-factor of unit
`n` of the betting sequence is at least `1 - Λ (n - 1)`. -/
theorem one_sub_le_efactorSeq {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n ω, 0 ≤ Λ n ω) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    1 - (Λ (n - 1) ω : ℝ) ≤ efactorSeq s Λ D n ω := by
  have := Rat.cast_le (K := ℝ).mpr (one_sub_le_betFactor h (hΛ (n - 1) ω) (D n ω))
  simpa [efactorSeq] using this

/-- Under `0 ≤ margin < bound` and stakes in `[0, 1]`, every e-factor of the
betting sequence is at most `2`. -/
theorem efactorSeq_le_two {s : StudySpec} (h : 0 ≤ s.margin ∧ s.margin < s.bound)
    {Λ : ℕ → Ω → ℚ} (hΛ : ∀ n ω, 0 ≤ Λ n ω ∧ Λ n ω ≤ 1) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    efactorSeq s Λ D n ω ≤ 2 := by
  have := Rat.cast_le (K := ℝ).mpr (betFactor_le_two h (hΛ (n - 1) ω) (D n ω))
  simpa [efactorSeq] using this

/-! ### Measurability of rational-valued processes

Rationals carry the discrete σ-algebra, so a rational-valued function is
measurable exactly when its level sets are, and any function of measurable
rational-valued functions is measurable. -/

/-- A rational-valued function whose level sets are measurable is
measurable. -/
theorem measurable_of_preimage_singleton {m : MeasurableSpace Ω} {f : Ω → ℚ}
    (h : ∀ q, MeasurableSet[m] (f ⁻¹' {q})) : Measurable[m] f :=
  measurable_to_countable' h

/-- The cast to the reals of a measurable rational-valued function is
measurable. -/
theorem measurable_ratCast {m : MeasurableSpace Ω} {f : Ω → ℚ} (hf : Measurable[m] f) :
    Measurable[m] fun ω => (f ω : ℝ) :=
  measurable_from_top.comp hf

/-- A rational-valued function whose cast to the reals is measurable is
measurable. -/
theorem measurable_of_ratCast {m : MeasurableSpace Ω} {f : Ω → ℚ}
    (hf : Measurable[m] fun ω => (f ω : ℝ)) : Measurable[m] f := by
  refine measurable_of_preimage_singleton fun q => ?_
  have : f ⁻¹' {q} = (fun ω => (f ω : ℝ)) ⁻¹' {(q : ℝ)} := by
    ext ω
    simp
  rw [this]
  exact hf (measurableSet_singleton _)

/-- Any function of a measurable rational-valued function is measurable. -/
theorem measurable_comp_rat {m : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
    {f : Ω → ℚ} (hf : Measurable[m] f) (g : ℚ → β) : Measurable[m] fun ω => g (f ω) :=
  measurable_from_top.comp hf

/-- Any function of two measurable rational-valued functions is
measurable. -/
theorem measurable_comp₂_rat {m : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
    {f g : Ω → ℚ} (hf : Measurable[m] f) (hg : Measurable[m] g) (h : ℚ → ℚ → β) :
    Measurable[m] fun ω => h (f ω) (g ω) :=
  (Measurable.of_discrete (f := fun p : ℚ × ℚ => h p.1 p.2)).comp (hf.prodMk hg)

/-- The cast to the reals of a measurable rational-valued function is strongly
measurable. -/
theorem stronglyMeasurable_ratCast {m : MeasurableSpace Ω} {f : Ω → ℚ} (hf : Measurable[m] f) :
    StronglyMeasurable[m] fun ω => (f ω : ℝ) :=
  (measurable_ratCast hf).stronglyMeasurable

/-- The e-factor of unit `n + 1` of the betting sequence is measurable at time
`n + 1` when the stake `Λ n` is measurable at time `n` and the score `D (n + 1)`
at time `n + 1`. -/
theorem efactorSeq_stronglyMeasurable {F : Filtration ℕ mΩ} (s : StudySpec) {Λ D : ℕ → Ω → ℚ}
    {n : ℕ} (hΛ : Measurable[F n] (Λ n)) (hD : Measurable[F (n + 1)] (D (n + 1))) :
    StronglyMeasurable[F (n + 1)] (efactorSeq s Λ D (n + 1)) := by
  have hΛ' : Measurable[F (n + 1)] (Λ n) := hΛ.mono (F.mono (Nat.le_succ n)) le_rfl
  have : Measurable[F (n + 1)] fun ω => betFactor s.bound s.margin (Λ n ω) (D (n + 1) ω) :=
    measurable_comp₂_rat hΛ' hD (betFactor s.bound s.margin)
  exact stronglyMeasurable_ratCast this

/-- The observed score of unit `n` is measurable when the arm and both arms'
scores of the unit are. -/
theorem observedScore_measurable {m : MeasurableSpace Ω} {A : ℕ → Ω → Arm} {Yc Yb : ℕ → Ω → ℚ}
    {n : ℕ} (hA : Measurable[m] (A n)) (hc : Measurable[m] (Yc n)) (hb : Measurable[m] (Yb n)) :
    Measurable[m] (observedScore A Yc Yb n) :=
  Measurable.ite (hA (MeasurableSpace.measurableSet_top (s := {Arm.candidate}))) hc hb

/-- The e-factor of unit `n + 1` of the assigned design is measurable at time
`n + 1` when the stake `Λ n` and the propensity `P n` are measurable at time
`n`, and the arm `A (n + 1)` and the observed score `D (n + 1)` at time
`n + 1`. -/
theorem assignedEfactorSeq_stronglyMeasurable {F : Filtration ℕ mΩ} (s : StudySpec)
    {Λ P D : ℕ → Ω → ℚ} {A : ℕ → Ω → Arm} {n : ℕ} (hΛ : Measurable[F n] (Λ n))
    (hP : Measurable[F n] (P n)) (hA : Measurable[F (n + 1)] (A (n + 1)))
    (hD : Measurable[F (n + 1)] (D (n + 1))) :
    StronglyMeasurable[F (n + 1)] (assignedEfactorSeq s Λ A P D (n + 1)) := by
  have hΛ' : Measurable[F (n + 1)] (Λ n) := hΛ.mono (F.mono (Nat.le_succ n)) le_rfl
  have hP' : Measurable[F (n + 1)] (P n) := hP.mono (F.mono (Nat.le_succ n)) le_rfl
  have : Measurable[F (n + 1)] fun ω =>
      efactor s.bound s.margin (Λ n ω) (.assigned (A (n + 1) ω) (P n ω) (D (n + 1) ω)) :=
    (Measurable.of_discrete (f := fun p : ℚ × Arm × ℚ × ℚ =>
      efactor s.bound s.margin p.1 (.assigned p.2.1 p.2.2.1 p.2.2.2))).comp
      (hΛ'.prodMk (hA.prodMk (hP'.prodMk hD)))
  exact stronglyMeasurable_ratCast this

/-- The assigned input of unit `n + 1` is measurable at time `n + 1` when the
arm `A (n + 1)` and the score `D (n + 1)` are measurable at time `n + 1` and
the propensity `P n` at time `n`. -/
theorem assignedInputs_measurable {F : Filtration ℕ mΩ} {A : ℕ → Ω → Arm} {P D : ℕ → Ω → ℚ}
    {n : ℕ} (hA : Measurable[F (n + 1)] (A (n + 1))) (hP : Measurable[F n] (P n))
    (hD : Measurable[F (n + 1)] (D (n + 1))) :
    Measurable[F (n + 1)] (assignedInputs A P D (n + 1)) := by
  have hP' : Measurable[F (n + 1)] (P n) := hP.mono (F.mono (Nat.le_succ n)) le_rfl
  have : assignedInputs A P D (n + 1) = fun ω => .assigned (A (n + 1) ω) (P n ω) (D (n + 1) ω) := by
    funext ω
    simp [assignedInputs]
  rw [this]
  exact (Measurable.of_discrete (f := fun p : Arm × ℚ × ℚ => Input.assigned p.1 p.2.1 p.2.2)).comp
    (hA.prodMk (hP'.prodMk hD))

/-- The indicator of the candidate arm of unit `n` is measurable at time `n`
when the arm is. -/
theorem candidateIndicator_stronglyMeasurable {m : MeasurableSpace Ω} {A : ℕ → Ω → Arm} {n : ℕ}
    (hA : Measurable[m] (A n)) : StronglyMeasurable[m] (candidateIndicator A n) :=
  stronglyMeasurable_const.indicator
    (hA (MeasurableSpace.measurableSet_top (s := {Arm.candidate})))

/-! ### The past together with both arms' scores -/

/-- The past `F n` is contained in the past together with both arms' scores of
unit `n + 1`. -/
theorem le_pastAndScores (F : Filtration ℕ mΩ) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ) :
    F n ≤ pastAndScores F Yc Yb n :=
  le_sup_left.trans le_sup_left

/-- The candidate arm's score of unit `n + 1` is measurable with respect to
the past together with both arms' scores of the unit. -/
theorem measurable_candidate_pastAndScores (F : Filtration ℕ mΩ) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ) :
    Measurable[pastAndScores F Yc Yb n] (Yc (n + 1)) :=
  measurable_iff_comap_le.mpr (le_sup_right.trans le_sup_left)

/-- The baseline arm's score of unit `n + 1` is measurable with respect to the
past together with both arms' scores of the unit. -/
theorem measurable_baseline_pastAndScores (F : Filtration ℕ mΩ) (Yc Yb : ℕ → Ω → ℚ) (n : ℕ) :
    Measurable[pastAndScores F Yc Yb n] (Yb (n + 1)) :=
  measurable_iff_comap_le.mpr le_sup_right

/-- When both arms' scores of unit `n + 1` are measurable at time `n + 1`, the
past together with both arms' scores of the unit is contained in `F (n + 1)`. -/
theorem pastAndScores_le_succ {F : Filtration ℕ mΩ} {Yc Yb : ℕ → Ω → ℚ} {n : ℕ}
    (hc : Measurable[F (n + 1)] (Yc (n + 1))) (hb : Measurable[F (n + 1)] (Yb (n + 1))) :
    pastAndScores F Yc Yb n ≤ F (n + 1) :=
  sup_le (sup_le (F.mono (Nat.le_succ n)) hc.comap_le) hb.comap_le

/-- When both arms' scores of unit `n + 1` are measurable at time `n + 1`, the
past together with both arms' scores of the unit is a sub-σ-algebra of the
whole. -/
theorem pastAndScores_le {F : Filtration ℕ mΩ} {Yc Yb : ℕ → Ω → ℚ} {n : ℕ}
    (hc : Measurable[F (n + 1)] (Yc (n + 1))) (hb : Measurable[F (n + 1)] (Yb (n + 1))) :
    pastAndScores F Yc Yb n ≤ mΩ :=
  (pastAndScores_le_succ hc hb).trans (F.le _)

/-- Assignment exogeneity with a positive floor on the propensity of unit
`n + 1` excludes an arm of that unit measurable at time `n`, on a probability
measure with both arms' scores of the unit measurable at time `n + 1`: the
conditional probability of the candidate arm given the past together with
both scores is then the arm's own indicator, which takes no value in
`[f, 1 - f]`. A ticket measurable at time `n` that determines the next arm
by `armOf` is likewise incompatible with exogeneity
(`assignmentExogenous_not_of_ticket_predictable`). -/
theorem assignmentExogenous_not_predictable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {A : ℕ → Ω → Arm} {P Yc Yb : ℕ → Ω → ℚ}
    (hex : AssignmentExogenous μ F A P Yc Yb) {n : ℕ}
    (hc : Measurable[F (n + 1)] (Yc (n + 1))) (hb : Measurable[F (n + 1)] (Yb (n + 1)))
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hA : Measurable[F n] (A (n + 1))) : False := by
  have hG : pastAndScores F Yc Yb n ≤ mΩ := pastAndScores_le hc hb
  have hAG : Measurable[pastAndScores F Yc Yb n] (A (n + 1)) :=
    hA.mono (le_pastAndScores F Yc Yb n) le_rfl
  have hI : StronglyMeasurable[pastAndScores F Yc Yb n] (candidateIndicator A (n + 1)) :=
    candidateIndicator_stronglyMeasurable hAG
  have hI_int : Integrable (candidateIndicator A (n + 1)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hAG.mono hG le_rfl)
      (MeasurableSpace.measurableSet_top (s := {Arm.candidate})))
  have h1 : μ[candidateIndicator A (n + 1) | pastAndScores F Yc Yb n] =
      candidateIndicator A (n + 1) :=
    condExp_of_stronglyMeasurable hG hI hI_int
  have h2 := hex.exogenous n
  rw [h1] at h2
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hae : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h2] with ω hω
    have hlo : (f : ℝ) ≤ P n ω := by exact_mod_cast (hfloor ω).1
    have hhi : (P n ω : ℝ) ≤ 1 - f := by
      have h' : ((P n ω : ℚ) : ℝ) ≤ ((1 - f : ℚ) : ℝ) := by exact_mod_cast (hfloor ω).2
      push_cast at h'
      exact h'
    simp only [candidateIndicator, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] at hω
    split_ifs at hω <;> linarith
  rw [ae_iff] at hae
  simp at hae

/-! ### Wealth -/

/-- The wealth after no admissions is one. -/
theorem wealth_zero (E : ℕ → Ω → ℝ) (ω : Ω) : wealth E 0 ω = 1 := by
  simp [wealth]

/-- Admitting one more unit multiplies the wealth by the unit's e-factor. -/
theorem wealth_succ (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    wealth E (n + 1) ω = wealth E n ω * E (n + 1) ω := by
  simp [wealth, Finset.prod_range_succ]

/-- The wealth is nonnegative when every e-factor is. -/
theorem wealth_nonneg {E : ℕ → Ω → ℝ} (h : ∀ n ω, 0 ≤ E (n + 1) ω) (n : ℕ) (ω : Ω) :
    0 ≤ wealth E n ω :=
  Finset.prod_nonneg fun i _ => h i ω

/-- The wealth after `n` admissions is measurable at time `n` when the
e-factor of every unit is measurable at the unit's admission. -/
theorem wealth_stronglyMeasurable {F : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ}
    (h : ∀ n, StronglyMeasurable[F (n + 1)] (E (n + 1))) (n : ℕ) :
    StronglyMeasurable[F n] (wealth E n) := by
  induction n with
  | zero =>
    have : wealth E 0 = fun _ => (1 : ℝ) := funext (wealth_zero E)
    rw [this]
    exact stronglyMeasurable_const
  | succ n ih =>
    have : wealth E (n + 1) = fun ω => wealth E n ω * E (n + 1) ω := funext (wealth_succ E n)
    rw [this]
    exact (ih.mono (F.mono (Nat.le_succ n))).mul (h n)

/-! ### The accepted prefix and the evidence process -/

/-- The accepted prefix of length zero is empty. -/
theorem prefixOf_zero (X : ℕ → Ω → Input) (ω : Ω) : prefixOf X 0 ω = [] := rfl

/-- The accepted prefix of length `n + 1` is the prefix of length `n` followed
by the input of unit `n + 1`. -/
theorem prefixOf_succ (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) :
    prefixOf X (n + 1) ω = prefixOf X n ω ++ [X (n + 1) ω] := by
  simp [prefixOf, List.range_succ]

/-- The accepted prefix of a score design is the accepted prefix of its
scored inputs. -/
theorem prefixInputs_eq_prefixOf (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    prefixInputs D n ω = prefixOf (scoredInputs D) n ω := rfl

/-- The accepted prefix of length zero of a score design is empty. -/
theorem prefixInputs_zero (D : ℕ → Ω → ℚ) (ω : Ω) : prefixInputs D 0 ω = [] := rfl

/-- The accepted prefix of length `n + 1` of a score design is the prefix of
length `n` followed by the scored input of unit `n + 1`. -/
theorem prefixInputs_succ (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    prefixInputs D (n + 1) ω = prefixInputs D n ω ++ [.scored (D (n + 1) ω)] :=
  prefixOf_succ (scoredInputs D) n ω

/-- The betting sequence of a score design is the e-factor sequence of its
scored inputs. -/
theorem efactorSeq_eq_efactorSeqOf (s : StudySpec) (Λ D : ℕ → Ω → ℚ) :
    efactorSeq s Λ D = efactorSeqOf s Λ (scoredInputs D) := rfl

/-- The betting sequence of a score design is also the e-factor sequence of
its paired inputs: a paired input and a scored input carrying the same score
have the same e-factor. -/
theorem efactorSeq_eq_efactorSeqOf_paired (s : StudySpec) (Λ D : ℕ → Ω → ℚ) :
    efactorSeq s Λ D = efactorSeqOf s Λ (pairedInputs D) := rfl

/-- The e-factor sequence of the assigned design is the e-factor sequence of
its assigned inputs. -/
theorem assignedEfactorSeq_eq_efactorSeqOf (s : StudySpec) (Λ : ℕ → Ω → ℚ) (A : ℕ → Ω → Arm)
    (P D : ℕ → Ω → ℚ) :
    assignedEfactorSeq s Λ A P D = efactorSeqOf s Λ (assignedInputs A P D) := rfl

/-- The e-factor sequence of the direct inputs of a host e-factor process is,
at every stake process, that process cast to the reals. -/
theorem efactorSeqOf_directInputs (s : StudySpec) (Λ E : ℕ → Ω → ℚ) :
    efactorSeqOf s Λ (directInputs E) = fun n ω => ((E n ω : ℚ) : ℝ) := rfl

/-- The evidence process of a score design is the evidence process of its
scored inputs. -/
theorem evidenceProcess_eq_evidenceProcessOf (s : StudySpec) (D : ℕ → Ω → ℚ) :
    evidenceProcess s D = evidenceProcessOf s (scoredInputs D) := rfl

/-- The wealth of a component at a constant stake over the accepted prefix of
length `n` of an input process, cast to the reals, is the wealth process of
the e-factor sequence of that input process at `n`. -/
theorem componentWealth_prefixOf_cast (s : StudySpec) (stake : ℚ) (X : ℕ → Ω → Input) (n : ℕ)
    (ω : Ω) :
    ((s.componentWealth stake (prefixOf X n ω) : ℚ) : ℝ) =
      wealth (efactorSeqOf s (fun _ _ => stake) X) n ω := by
  induction n with
  | zero =>
    rw [prefixOf_zero, wealth_zero]
    simp [StudySpec.componentWealth, componentWealth_nil]
  | succ n ih =>
    rw [prefixOf_succ, StudySpec.componentWealth_append, wealth_succ, Rat.cast_mul, ih]
    rfl

/-- The wealth of a component at a constant stake over the accepted prefix of
length `n` of a score design, cast to the reals, is the wealth process of its
betting sequence at `n`. -/
theorem componentWealth_prefixInputs_cast (s : StudySpec) (stake : ℚ) (D : ℕ → Ω → ℚ) (n : ℕ)
    (ω : Ω) :
    ((s.componentWealth stake (prefixInputs D n ω) : ℚ) : ℝ) =
      wealth (efactorSeq s (fun _ _ => stake) D) n ω :=
  componentWealth_prefixOf_cast s stake (scoredInputs D) n ω

/-- The evidence over the accepted prefix of length `n` of an input process
at the stakes `stakes`, cast to the reals, is the mean at `n` of the wealth
processes of the e-factor sequences of that input process at those stakes. -/
theorem evidence_prefixOf_cast (s : StudySpec) (stakes : List ℚ) (X : ℕ → Ω → Input) (n : ℕ)
    (ω : Ω) :
    ((s.evidence stakes (prefixOf X n ω) : ℚ) : ℝ) =
      mixture stakes (fun stake => wealth (efactorSeqOf s (fun _ _ => stake) X)) n ω := by
  simp only [StudySpec.evidence, evidence, mixture, Rat.cast_div, Rat.cast_list_sum,
    Rat.cast_natCast, List.map_map]
  congr 2
  refine List.map_congr_left fun stake _ => ?_
  exact componentWealth_prefixOf_cast s stake X n ω

/-- The evidence over the accepted prefix of length `n` of a score design at
the stakes `stakes`, cast to the reals, is the mean at `n` of the wealth
processes of the betting sequences at those stakes. -/
theorem evidence_prefixInputs_cast (s : StudySpec) (stakes : List ℚ) (D : ℕ → Ω → ℚ) (n : ℕ)
    (ω : Ω) :
    ((s.evidence stakes (prefixInputs D n ω) : ℚ) : ℝ) =
      mixture stakes (fun stake => wealth (efactorSeq s (fun _ _ => stake) D)) n ω :=
  evidence_prefixOf_cast s stakes (scoredInputs D) n ω

/-- The evidence process of an input process at `n` is the evidence over its
accepted prefix of length `n` under the constant grid of the study, cast to
the reals. -/
theorem evidenceProcessOf_eq_cast (s : StudySpec) (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) :
    evidenceProcessOf s X n ω = ((s.evidence s.stakes.components (prefixOf X n ω) : ℚ) : ℝ) :=
  (evidence_prefixOf_cast s s.stakes.components X n ω).symm

/-- The evidence process of a score design at `n` is the evidence over the
accepted prefix of length `n` under the constant grid of the study, cast to
the reals. -/
theorem evidenceProcess_eq_cast (s : StudySpec) (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    evidenceProcess s D n ω =
      ((s.evidence s.stakes.components (prefixInputs D n ω) : ℚ) : ℝ) :=
  (evidence_prefixInputs_cast s s.stakes.components D n ω).symm

/-- The evidence over the accepted prefix of the paired inputs of a score
process is the evidence over the accepted prefix of its scored inputs: a
paired input and a scored input carrying the same score have the same
e-factor. -/
theorem evidence_paired_eq_scored (s : StudySpec) (stakes : List ℚ) (D : ℕ → Ω → ℚ) (n : ℕ)
    (ω : Ω) :
    s.evidence stakes (prefixOf (pairedInputs D) n ω) = s.evidence stakes (prefixInputs D n ω) := by
  apply Rat.cast_injective (α := ℝ)
  rw [evidence_prefixOf_cast, evidence_prefixInputs_cast]
  rfl

/-- The wealth of a component under a stake rule over the accepted prefix of
length `n` of an input process, cast to the reals, is the wealth process of
the e-factor sequence of that input process whose stake after `i` admissions
is the rule applied to the accepted prefix of length `i`. -/
theorem componentWealthWith_prefixOf_cast (s : StudySpec) (rule : List Input → ℚ)
    (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) :
    ((s.componentWealthWith rule (prefixOf X n ω) : ℚ) : ℝ) =
      wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X) n ω := by
  induction n with
  | zero =>
    rw [prefixOf_zero, wealth_zero]
    simp [StudySpec.componentWealthWith, componentWealthWith_nil]
  | succ n ih =>
    rw [prefixOf_succ, StudySpec.componentWealthWith_append, wealth_succ, Rat.cast_mul, ih]
    rfl

/-- The wealth of a component under a stake rule over the accepted prefix of
length `n` of a score design, cast to the reals, is the wealth process of the
betting sequence whose stake after `i` admissions is the rule applied to the
accepted prefix of length `i`. -/
theorem componentWealthWith_prefixInputs_cast (s : StudySpec) (rule : List Input → ℚ)
    (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    ((s.componentWealthWith rule (prefixInputs D n ω) : ℚ) : ℝ) =
      wealth (efactorSeq s (fun i ω => rule (prefixInputs D i ω)) D) n ω :=
  componentWealthWith_prefixOf_cast s rule (scoredInputs D) n ω

/-- The evidence under stake rules over the accepted prefix of length `n` of
an input process, cast to the reals, is the mean over the rules at `n` of the
wealth processes of the e-factor sequences of that input process whose stakes
are the rules applied to the accepted prefixes before each step. -/
theorem evidenceWith_prefixOf_cast (s : StudySpec) (rules : List (List Input → ℚ))
    (X : ℕ → Ω → Input) (n : ℕ) (ω : Ω) :
    ((s.evidenceWith rules (prefixOf X n ω) : ℚ) : ℝ) =
      mixture rules
        (fun rule => wealth (efactorSeqOf s (fun i ω => rule (prefixOf X i ω)) X)) n ω := by
  simp only [StudySpec.evidenceWith, evidenceWith, mixture, Rat.cast_div, Rat.cast_list_sum,
    Rat.cast_natCast, List.map_map]
  congr 2
  refine List.map_congr_left fun rule _ => ?_
  exact componentWealthWith_prefixOf_cast s rule X n ω

/-- The evidence under stake rules over the accepted prefix of length `n` of
a score design, cast to the reals, is the mean at `n` of the wealth processes
of the betting sequences whose stakes are the rules applied to the accepted
prefixes before each step. -/
theorem evidenceWith_prefixInputs_cast (s : StudySpec) (rules : List (List Input → ℚ))
    (D : ℕ → Ω → ℚ) (n : ℕ) (ω : Ω) :
    ((s.evidenceWith rules (prefixInputs D n ω) : ℚ) : ℝ) =
      (rules.map fun rule =>
        wealth (efactorSeq s (fun i ω => rule (prefixInputs D i ω)) D) n ω).sum /
        rules.length :=
  evidenceWith_prefixOf_cast s rules (scoredInputs D) n ω

/-- The rejection set under the constant grid of the study is the rejection
set under the constant rules of the grid: the evidence over the grid is the
evidence under its rules (`StudySpec.evidenceWith_const`). -/
theorem rejectionSet_eq_rejectionSetWith (s : StudySpec) (X : ℕ → Ω → Input)
    (V : ℕ → Ω → List Verdict) : rejectionSet s X V = rejectionSetWith s s.stakes.rules X V := by
  ext ω
  simp only [rejectionSet, rejectionSetWith, Set.mem_ofPred_eq, StudySpec.evidenceWith_const]

/-- The number of false rejections under the constant grids of the studies
is the number under the constant rules of every grid. -/
theorem falseRejectionCount_eq_falseRejectionCountWith (studies : List StudySpec)
    (NullHolds : Fin studies.length → Prop) (X : Fin studies.length → ℕ → Ω → Input)
    (V : Fin studies.length → ℕ → Ω → List Verdict) :
    falseRejectionCount studies NullHolds X V =
      falseRejectionCountWith studies (fun i => (studies.get i).stakes.rules) NullHolds X V := by
  funext ω
  simp only [falseRejectionCount, falseRejectionCountWith, rejectionSet_eq_rejectionSetWith]

/-- Any function of the accepted prefix of length `n` of an input process is
measurable at time `n` when the input of every unit is measurable at the
unit's admission: a stake rule applied to the accepted prefix before a step is
predictable, whatever the design. -/
theorem measurable_comp_prefixOf {F : Filtration ℕ mΩ} {X : ℕ → Ω → Input}
    (hX : ∀ n, Measurable[F (n + 1)] (X (n + 1))) (g : List Input → ℚ) (n : ℕ) :
    Measurable[F n] fun ω => g (prefixOf X n ω) := by
  induction n generalizing g with
  | zero =>
    have : (fun ω => g (prefixOf X 0 ω)) = fun _ => g [] := funext fun ω => by
      rw [prefixOf_zero]
    rw [this]
    exact measurable_const
  | succ n ih =>
    refine measurable_of_preimage_singleton fun q => ?_
    have hset : (fun ω => g (prefixOf X (n + 1) ω)) ⁻¹' {q} =
        ⋃ x : Input, (X (n + 1) ⁻¹' {x} ∩
          (fun ω => g (prefixOf X n ω ++ [x])) ⁻¹' {q}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        prefixOf_succ]
      constructor
      · intro h
        exact ⟨X (n + 1) ω, rfl, h⟩
      · rintro ⟨x, rfl, h⟩
        exact h
    rw [hset]
    exact MeasurableSet.iUnion fun x => (hX n (measurableSet_singleton x)).inter
      (F.mono (Nat.le_succ n) _
        (ih (fun l => g (l ++ [x])) (measurableSet_singleton q)))

/-- Any function of the accepted prefix of length `n` of a score design is
measurable at time `n` when the score of every unit is measurable at the
unit's admission: a stake rule applied to the accepted prefix before a step is
predictable. -/
theorem measurable_comp_prefixInputs {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℚ}
    (hD : ∀ n, Measurable[F (n + 1)] (D (n + 1))) (g : List Input → ℚ) (n : ℕ) :
    Measurable[F n] fun ω => g (prefixInputs D n ω) :=
  measurable_comp_prefixOf (X := scoredInputs D)
    (fun n => measurable_comp_rat (hD n) Input.scored) g n

/-- The first crossing index is at most `maxAdmitted`. -/
theorem crossingIndex_le (s : StudySpec) (D : ℕ → Ω → ℚ) (ω : Ω) :
    crossingIndex s D ω ≤ s.maxAdmitted :=
  hittingBtwn_le ω

end Savi.Theory

end
