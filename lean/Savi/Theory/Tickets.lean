import Savi.Theory.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Uniform tickets and assignment exogeneity

The distribution of the enrollment tickets as a named modeling assumption at
the host boundary, and the bridge from it to assignment exogeneity: when the
ticket drawn for each unit is uniform on the ticket space and independent of
the past together with both arms' scores of the unit, the recorded propensity
lies on the ticket grid, and the arm is the one the propensity decides with
the ticket, the assignment is exogenous. The equality of the conditional
probability of the candidate arm with the recorded propensity is exact
because the propensity `k / 2^53` is the fraction of tickets below `k`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Savi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Tickets carry the discrete σ-algebra: every set of tickets is
measurable. -/
instance Ticket.instMeasurableSpace : MeasurableSpace Ticket := ⊤

/-- Tickets are countable: the value determines the ticket. `Countable` is a
proposition, so the toolchain registers the instance as a theorem and the
axiom checks enumerate it. -/
instance Ticket.instCountable : Countable Ticket :=
  Function.Injective.countable (f := Ticket.value) fun a b h => by
    cases a
    cases b
    cases h
    rfl

/-- Uniform tickets: a modeling assumption at the host boundary on the host's
entropy. The ticket `T n` drawn for unit `n + 1` is measurable, uniform on
the ticket space (for every `k ≤ 2^53`, the tickets below `k` have measure
`k / 2^53`), and independent of the past together with both arms' scores of
unit `n + 1`. Stored data cannot check it: the store holds one ticket per
unit and nothing about the distribution it was drawn from. -/
structure UniformTickets (μ : Measure Ω) (F : Filtration ℕ mΩ) (T : ℕ → Ω → Ticket)
    (Yc Yb : ℕ → Ω → ℚ) : Prop where
  /-- The ticket drawn for unit `n + 1` is measurable. -/
  measurable : ∀ n, Measurable (T n)
  /-- The ticket drawn for unit `n + 1` is uniform on the ticket space: for
  every `k ≤ 2^53`, the tickets below `k` have measure `k / 2^53`. -/
  uniform : ∀ n, ∀ k ≤ Ticket.space, μ.real {ω | (T n ω).value < k} = (k : ℝ) / 2 ^ 53
  /-- The ticket drawn for unit `n + 1` is independent of the past together
  with both arms' scores of unit `n + 1`. -/
  indep : ∀ n, Indep (MeasurableSpace.comap (T n) inferInstance) (pastAndScores F Yc Yb n) μ

end Savi

namespace Savi.Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem measurable_armOf {m : MeasurableSpace Ω} {P : Ω → ℚ} {T : Ω → Ticket}
    (hP : Measurable[m] P) (hT : Measurable[m] T) : Measurable[m] fun ω => armOf (P ω) (T ω) :=
  (Measurable.of_discrete (f := fun p : ℚ × Ticket => armOf p.1 p.2)).comp
    (f := fun ω => (P ω, T ω)) (hP.prodMk hT)

/-- An arm of unit `n + 1` determined by propensity `P n` and a ticket `T n`
measurable at time `n` is incompatible with `AssignmentExogenous` under a
positive floor on the propensity, on a probability measure with both arms'
scores of the unit measurable at time `n + 1`: such an arm is measurable at time `n`
(`assignmentExogenous_not_predictable`); `AssignmentExogenous_of_uniformTickets`
takes the ticket of unit `n + 1` measurable at time `n + 1`. -/
theorem assignmentExogenous_not_of_ticket_predictable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {A : ℕ → Ω → Arm} {P Yc Yb : ℕ → Ω → ℚ} {T : ℕ → Ω → Ticket}
    (hex : AssignmentExogenous μ F A P Yc Yb) {n : ℕ}
    (hc : Measurable[F (n + 1)] (Yc (n + 1))) (hb : Measurable[F (n + 1)] (Yb (n + 1)))
    {f : ℚ} (hf : 0 < f) (hfloor : ∀ ω, f ≤ P n ω ∧ P n ω ≤ 1 - f)
    (hT : Measurable[F n] (T n)) (hA : A (n + 1) = fun ω => armOf (P n ω) (T n ω)) : False := by
  refine assignmentExogenous_not_predictable hex hc hb hf hfloor ?_
  rw [hA]
  exact measurable_armOf (hex.propensity_measurable n) hT

/-- The count `k` of a propensity `k / 2^53` on the ticket grid is
`⌊p · 2^53⌋₊`. -/
theorem natFloor_of_grid {p : ℚ} {k : ℕ} (h : p = k / 2 ^ 53) : ⌊p * 2 ^ 53⌋₊ = k := by
  rw [h, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

/-- The conditional expectation given a sub-σ-algebra `m` of the ambient one
of the indicator of a measurable set whose measure factors against every
`m`-measurable set is the measure of the set, on a finite measure. -/
theorem condExp_indicator_of_indep {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {S : Set Ω} (hS : MeasurableSet[mΩ] S)
    (hind : ∀ B, MeasurableSet[m] B → μ (S ∩ B) = μ S * μ B) :
    μ[S.indicator (1 : Ω → ℝ) | m] =ᵐ[μ] fun _ => μ.real S := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := fun _ => μ.real S) hm
    ((integrable_const (1 : ℝ)).indicator hS) (fun B _ _ => (integrable_const _).integrableOn)
    (fun B hB _ => ?_) aestronglyMeasurable_const).symm
  rw [setIntegral_const, setIntegral_indicator hS, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, Set.inter_comm]
  simp only [measureReal_def]
  rw [hind B hB, ENNReal.toReal_mul, mul_comm]

/-- When the arm of unit `m` is the one the propensity `K / 2^53` decides with
the ticket `T`, for a count `K` at most the number of tickets, the indicator
of the candidate arm is the sum over the counts `k` at most the number of
tickets of the indicator of `K = k` applied to the indicator of the ticket
being below `k`. -/
theorem candidateIndicator_eq_sum {A : ℕ → Ω → Arm} {T : Ω → Ticket} {K : Ω → ℕ} {m : ℕ}
    (hK : ∀ ω, K ω ≤ Ticket.space) (hA : ∀ ω, A m ω = armOf ((K ω : ℚ) / 2 ^ 53) (T ω)) :
    candidateIndicator A m = ∑ k ∈ Finset.range (Ticket.space + 1),
      {ω | K ω = k}.indicator ({ω | (T ω).value < k}.indicator (1 : Ω → ℝ)) := by
  funext ω
  rw [Finset.sum_apply, Finset.sum_eq_single (K ω)]
  · simp [candidateIndicator, Set.indicator_apply, hA, armOf_ticket_bound]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hK ω))) h

/-- Given a sub-σ-algebra `G`, a measurable ticket `T` uniform on the ticket
space and independent of `G`, a `G`-measurable count `K` at most the number
of tickets, and the arm of unit `m` the one the propensity `K / 2^53` decides
with the ticket, the conditional expectation given `G` of the indicator of
the candidate arm of unit `m` is `K / 2^53`, on a finite measure. -/
theorem condExp_candidateIndicator_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {T : Ω → Ticket} (hT : Measurable[mΩ] T)
    (huniform : ∀ k ≤ Ticket.space, μ.real {ω | (T ω).value < k} = (k : ℝ) / 2 ^ 53)
    (hind : Indep (MeasurableSpace.comap T inferInstance) G μ)
    {K : Ω → ℕ} (hK : Measurable[G] K) (hKle : ∀ ω, K ω ≤ Ticket.space)
    {A : ℕ → Ω → Arm} {m : ℕ} (hA : ∀ ω, A m ω = armOf ((K ω : ℚ) / 2 ^ 53) (T ω)) :
    μ[candidateIndicator A m | G] =ᵐ[μ] fun ω => (K ω : ℝ) / 2 ^ 53 := by
  have hS : ∀ k, MeasurableSet[mΩ] {ω | (T ω).value < k} := fun k =>
    hT (MeasurableSpace.measurableSet_top (s := {t : Ticket | t.value < k}))
  have hSc : ∀ k, MeasurableSet[MeasurableSpace.comap T inferInstance] {ω | (T ω).value < k} :=
    fun k => comap_measurable T (MeasurableSpace.measurableSet_top (s := {t : Ticket | t.value < k}))
  have hKk : ∀ k, MeasurableSet[G] {ω | K ω = k} := fun k => hK (measurableSet_singleton k)
  have hint : ∀ k, Integrable ({ω | (T ω).value < k}.indicator (1 : Ω → ℝ)) μ := fun k =>
    (integrable_const (1 : ℝ)).indicator (hS k)
  have hcond : ∀ k ∈ Finset.range (Ticket.space + 1),
      μ[{ω | (T ω).value < k}.indicator (1 : Ω → ℝ) | G] =ᵐ[μ] fun _ => (k : ℝ) / 2 ^ 53 :=
    fun k hk => by
      rw [← huniform k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      exact condExp_indicator_of_indep (μ := μ) hG (hS k) fun B hB =>
        (hind.indepSet_of_measurableSet (hSc k) hB).measure_inter_eq_mul
  have hterm : ∀ k ∈ Finset.range (Ticket.space + 1),
      μ[{ω | K ω = k}.indicator ({ω | (T ω).value < k}.indicator (1 : Ω → ℝ)) | G] =ᵐ[μ]
        {ω | K ω = k}.indicator fun _ => (k : ℝ) / 2 ^ 53 := fun k hk => by
    refine (condExp_indicator (hint k) (hKk k)).trans ?_
    filter_upwards [hcond k hk] with ω hω
    simp only [Set.indicator_apply, hω]
  rw [candidateIndicator_eq_sum hKle hA]
  refine (condExp_finsetSum (fun k _ => (hint k).indicator (hG _ (hKk k))) G).trans ?_
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (Ticket.space + 1),
      μ[{ω | K ω = k}.indicator ({ω | (T ω).value < k}.indicator (1 : Ω → ℝ)) | G] ω =
        {ω | K ω = k}.indicator (fun _ => (k : ℝ) / 2 ^ 53) ω :=
    (Filter.eventually_all_finset _).mpr hterm
  filter_upwards [hall] with ω hω
  rw [Finset.sum_apply, Finset.sum_congr rfl hω, Finset.sum_eq_single (K ω)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hKle ω))) h

end Savi.Theory

namespace Savi

open Theory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under uniform tickets on a probability measure, both arms' scores of
every unit measurable, propensities measurable at the step they are recorded
and on the ticket grid (`P n ω = k / 2^53` for a natural `k ≤ 2^53`, which
`propensity_grid` provides for the runtime's `propensity`), tickets measurable
at the unit's admission, and the arm of unit `n + 1` the one the propensity
`P n` decides with the ticket `T n`, the assignment is exogenous: given the
past together with both arms' scores of unit `n + 1`, the candidate arm has
conditional probability the recorded propensity. The equality is exact
because the propensity `k / 2^53` is the fraction of tickets below `k`, the
tickets the propensity assigns the candidate arm (`armOf_ticket_bound`),
which is why the runtime records propensities on the ticket grid. Uniform
tickets, the measurability of both arms' scores (which the measurability
fields of `CounterfactualNull` imply), the measurability of the propensity at
the step it is recorded and of the ticket at the unit's admission are modeling
assumptions; the grid form of the propensity is `propensity_grid` and the arm
equation is the invariant `arms_from_tickets`, each read as a statement about
the processes. -/
theorem AssignmentExogenous_of_uniformTickets {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} {T : ℕ → Ω → Ticket} {Yc Yb : ℕ → Ω → ℚ}
    (hT : UniformTickets μ F T Yc Yb)
    (hc : ∀ n, Measurable (Yc (n + 1))) (hb : ∀ n, Measurable (Yb (n + 1)))
    {P : ℕ → Ω → ℚ} (hP : ∀ n, Measurable[F n] (P n))
    (hgrid : ∀ n ω, ∃ k : ℕ, k ≤ Ticket.space ∧ P n ω = k / 2 ^ 53)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n))
    {A : ℕ → Ω → Arm} (hA : ∀ n ω, A (n + 1) ω = armOf (P n ω) (T n ω)) :
    AssignmentExogenous μ F A P Yc Yb := by
  have hG (n : ℕ) : pastAndScores F Yc Yb n ≤ mΩ :=
    sup_le (sup_le (F.le n) (hc n).comap_le) (hb n).comap_le
  refine { propensity_measurable := hP, arm_measurable := fun n => ?_,
           scores_le := hG, exogenous := fun n => ?_ }
  · have hP' : Measurable[F (n + 1)] (P n) := (hP n).mono (F.mono (Nat.le_succ n)) le_rfl
    have : A (n + 1) = fun ω => armOf (P n ω) (T n ω) := funext (hA n)
    rw [this]
    exact measurable_armOf hP' (hTF n)
  · have hFG : F n ≤ pastAndScores F Yc Yb n := le_pastAndScores F Yc Yb n
    have hKspec : ∀ ω, ⌊P n ω * 2 ^ 53⌋₊ ≤ Ticket.space ∧
        P n ω = (⌊P n ω * 2 ^ 53⌋₊ : ℚ) / 2 ^ 53 := fun ω => by
      obtain ⟨k, hk, hPk⟩ := hgrid n ω
      rw [natFloor_of_grid hPk]
      exact ⟨hk, hPk⟩
    have hK : Measurable[pastAndScores F Yc Yb n] fun ω => ⌊P n ω * 2 ^ 53⌋₊ :=
      measurable_comp_rat ((hP n).mono hFG le_rfl) fun p => ⌊p * 2 ^ 53⌋₊
    refine (condExp_candidateIndicator_eq (hG n) (hT.measurable n) (hT.uniform n) (hT.indep n) hK
      (fun ω => (hKspec ω).1) (fun ω => ?_)).trans (Filter.Eventually.of_forall fun ω => ?_)
    · rw [hA n ω, ← (hKspec ω).2]
    · obtain ⟨k, hk, hPk⟩ := hgrid n ω
      beta_reduce
      rw [natFloor_of_grid hPk, hPk]
      push_cast
      rfl

end Savi

end
