import Savi.Core.Basic
import Savi.Core.Rat
import Savi.Spec.Study

/-!
# Enrollment, selection and assignment

The enrollment the library returns, selection by the enrollment ticket, the
arm decided by a propensity and a ticket, and the propensity of the
candidate arm as a count of tickets over `2^53`.
-/

namespace Savi

/-- The enrollment of one unit, as the library returns it. -/
structure Enrollment where
  /-- The position of the unit in enrollment order, dense from 0. -/
  ordinal : Nat
  /-- The unit. -/
  unit : UnitId
  /-- The ticket drawn at enrollment. -/
  ticket : Ticket
  /-- Whether the unit is selected for scoring. -/
  selected : Bool
  /-- The arm, for comparative designs only. -/
  arm : Option Arm
  /-- The probability of `candidate` at enrollment. -/
  propensity : Option Rat
deriving DecidableEq, Repr

/-- Selection decided by the ticket: `all` selects every ticket, and
`ratio p` selects exactly the tickets below `p · 2^53`. -/
def selected (s : StudySpec) (t : Ticket) : Bool :=
  match s.selection with
  | .all => true
  | .ratio p => Decidable.decide ((t.value : Rat) < p * 2 ^ 53)

/-- Selection is the registered function of the ticket alone: `all` selects
every ticket, and `ratio p` selects exactly the tickets below `p · 2^53`. -/
theorem selection_deterministic (s : StudySpec) (t : Ticket) :
    selected s t = match s.selection with
      | .all => true
      | .ratio p => Decidable.decide ((t.value : Rat) < p * 2 ^ 53) := rfl

/-- The arm decided by the propensity `p` of the candidate arm and a ticket:
`candidate` exactly when the ticket is below `p · 2^53`. -/
def armOf (p : Rat) (t : Ticket) : Arm :=
  if (t.value : Rat) < p * 2 ^ 53 then .candidate else .baseline

/-- The arm is `candidate` exactly when the ticket is below `p · 2^53`. -/
theorem armOf_candidate_iff (p : Rat) (t : Ticket) :
    armOf p t = .candidate ↔ (t.value : Rat) < p * 2 ^ 53 := by
  unfold armOf
  split <;> simp [*]

/-- The arm is `baseline` exactly when the ticket is at least `p · 2^53`. -/
theorem armOf_baseline_iff (p : Rat) (t : Ticket) :
    armOf p t = .baseline ↔ p * 2 ^ 53 ≤ (t.value : Rat) := by
  unfold armOf
  split <;> simp [*] <;> grind

/-- The propensity `k / 2^53` assigns the candidate arm exactly to the
tickets below `k`. -/
theorem armOf_ticket_bound (k : Nat) (t : Ticket) :
    armOf (k / 2 ^ 53) t = .candidate ↔ t.value < k := by
  rw [armOf_candidate_iff, Rat.div_mul_cancel (by decide)]
  exact Rat.natCast_lt_natCast

/-- A propensity at most `0` assigns every ticket to the baseline arm. -/
theorem armOf_of_nonpos {p : Rat} (hp : p ≤ 0) (t : Ticket) : armOf p t = .baseline := by
  rw [armOf_baseline_iff]
  have : (0 : Rat) ≤ t.value := Rat.natCast_nonneg
  grind

/-- A propensity at least `1` assigns every ticket to the candidate arm. -/
theorem armOf_of_one_le {p : Rat} (hp : 1 ≤ p) (t : Ticket) : armOf p t = .candidate := by
  rw [armOf_candidate_iff]
  have h1 : (t.value : Rat) < 9007199254740992 := by
    have := Rat.natCast_lt_natCast.mpr t.lt
    simpa using this
  have hN : (2 : Rat) ^ 53 = 9007199254740992 := by decide
  rw [hN]
  grind

/-- The tickets with value below `n`, in increasing order of value; at most
every ticket. `Ticket.below Ticket.space` lists every ticket, and a statement
about every ticket is made over it; evaluated at `Ticket.space` it would
build a list of `2^53` tickets, so it serves statements, not computation. -/
def Ticket.below (n : Nat) : List Ticket :=
  (List.range (min n Ticket.space)).pmap Ticket.mk
    (fun _ h => Nat.lt_of_lt_of_le (List.mem_range.mp h) (Nat.min_le_right n Ticket.space))

/-- There are `min n Ticket.space` tickets with value below `n`. -/
theorem Ticket.length_below (n : Nat) : (Ticket.below n).length = min n Ticket.space := by
  unfold Ticket.below
  rw [List.length_pmap, List.length_range]

namespace Counting

/-- Among the naturals below `n`, exactly `min n k` are below `k`. -/
theorem countP_range_lt (n k : Nat) :
    (List.range n).countP (fun v => Decidable.decide (v < k)) = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases h : n < k
    · simp [h]
      omega
    · simp [h]
      omega

end Counting

/-- Among the tickets with value below `n`, the propensity `k / 2^53`
assigns the candidate arm to exactly `min (min n Ticket.space) k`. -/
theorem Ticket.countP_below (n k : Nat) :
    (Ticket.below n).countP (fun t => Decidable.decide (armOf (k / 2 ^ 53) t = .candidate)) =
      min (min n Ticket.space) k := by
  unfold Ticket.below
  rw [List.countP_pmap]
  have h : ∀ x ∈ (List.range (min n Ticket.space)).attach,
      (fun (a : {x // x ∈ List.range (min n Ticket.space)}) =>
        Decidable.decide
          (armOf (k / 2 ^ 53)
            (Ticket.mk a.val
              (Nat.lt_of_lt_of_le (List.mem_range.mp a.property) (Nat.min_le_right n Ticket.space)))
            = .candidate)) x = true ↔
      (fun (a : {x // x ∈ List.range (min n Ticket.space)}) => Decidable.decide (a.val < k)) x
        = true := by
    intro x _
    simp only [decide_eq_true_eq]
    exact armOf_ticket_bound k _
  rw [List.countP_congr h]
  exact (List.countP_attach (p := fun v => Decidable.decide (v < k))).trans
    (Counting.countP_range_lt _ k)

/-- The propensity `k / 2^53` with `k ≤ 2^53` assigns the candidate arm to
exactly `k` of the `2^53` tickets. -/
theorem armOf_candidate_count (k : Nat) (hk : k ≤ Ticket.space) :
    (Ticket.below Ticket.space).countP
      (fun t => Decidable.decide (armOf (k / 2 ^ 53) t = .candidate)) = k := by
  rw [Ticket.countP_below]
  omega

/-- The count of tickets assigned the candidate arm: the integer `k` kept
inside `[1, 2^53 - 1]`, so that the propensity `k / 2^53` assigns each arm
to at least one ticket. -/
def clampIndex (k : Int) : Nat := (max 1 (min k (2 ^ 53 - 1))).toNat

/-- `clampIndex k` is positive. -/
theorem clampIndex_pos (k : Int) : 0 < clampIndex k := by
  unfold clampIndex
  omega

/-- `clampIndex k` is below `2^53`. -/
theorem clampIndex_lt (k : Int) : clampIndex k < 2 ^ 53 := by
  unfold clampIndex
  omega

/-- `clampIndex k` is `k` when `k` lies in `[1, 2^53 - 1]`. -/
theorem clampIndex_eq {k : Int} (h1 : 1 ≤ k) (h2 : k ≤ 2 ^ 53 - 1) : (clampIndex k : Int) = k := by
  unfold clampIndex
  omega

/-- `clampIndex k`, as an integer, is `max 1 (min k (2 ^ 53 - 1))`. -/
theorem clampIndex_intCast (k : Int) : (clampIndex k : Int) = max 1 (min k (2 ^ 53 - 1)) := by
  unfold clampIndex
  omega

/-- The count of tickets the allocation assigns the candidate arm for the
next unit, before it is kept inside `[1, 2^53 - 1]`, given the evidence `e`
of the accepted prefix at enrollment. Without an allocation the count is
`2^52`, the propensity `1 / 2`. A fixed allocation `c` takes `⌈c · 2^53⌉`,
the least count whose propensity is at or above `c`. An adaptive allocation
with floor `f` takes the count nearest to `e / (1 + e) · 2^53`, ties
rounding up, kept inside `[⌈f · 2^53⌉, ⌊(1 - f) · 2^53⌋]`: evidence `1`
gives `1 / 2`, and growing evidence moves the count toward the candidate
arm. The quotient `e / (1 + e)` is the toolchain's total division, which is
`0` when `e` is `-1`; the evidence of an accepted prefix is nonnegative
whenever every e-factor is (`evidence_nonneg`). -/
def allocationIndex (s : StudySpec) (e : Rat) : Int :=
  match s.allocation with
  | none => 2 ^ 52
  | some (.fixed c) => (c * 2 ^ 53).ceil
  | some (.adaptive f) =>
      max (f * 2 ^ 53).ceil
        (min ((1 - f) * 2 ^ 53).floor (e / (1 + e) * 2 ^ 53 + 1 / 2).floor)

/-- The propensity of the candidate arm for the next unit, given the
evidence `e` of the accepted prefix at enrollment: `k / 2^53` with `k` the
allocation's count (`allocationIndex`) kept inside `[1, 2^53 - 1]`. Exactly
`k` of the `2^53` tickets are assigned the candidate arm by it
(`armOf_candidate_count`), so under a ticket drawn uniformly it is the
probability of `candidate`. Designs without an allocation do not use it. -/
def propensity (s : StudySpec) (e : Rat) : Rat :=
  (clampIndex (allocationIndex s e) : Rat) / 2 ^ 53

/-- The propensity is `k / 2^53` for a natural `k` with `0 < k < 2^53`. -/
theorem propensity_grid (s : StudySpec) (e : Rat) :
    ∃ k : Nat, 0 < k ∧ k < 2 ^ 53 ∧ propensity s e = k / 2 ^ 53 :=
  ⟨clampIndex (allocationIndex s e), clampIndex_pos _, clampIndex_lt _, rfl⟩

/-- The propensity lies strictly between `0` and `1`. -/
theorem propensity_pos_lt_one (s : StudySpec) (e : Rat) :
    0 < propensity s e ∧ propensity s e < 1 := by
  unfold propensity
  have h1 : (0 : Rat) < (clampIndex (allocationIndex s e) : Rat) :=
    Rat.natCast_pos.mpr (clampIndex_pos _)
  have h2 : (clampIndex (allocationIndex s e) : Rat) < 9007199254740992 := by
    have := Rat.natCast_lt_natCast.mpr (clampIndex_lt (allocationIndex s e))
    simpa using this
  have hN : (2 : Rat) ^ 53 = 9007199254740992 := by decide
  rw [hN]
  constructor
  · rw [Rat.lt_div_iff (by decide)]
    grind
  · rw [Rat.div_lt_iff (by decide)]
    grind

/-- The arm decided by the propensity is `candidate` exactly when the ticket
is below the propensity's count of candidate tickets. -/
theorem armOf_propensity_iff (s : StudySpec) (e : Rat) (t : Ticket) :
    armOf (propensity s e) t = .candidate ↔ t.value < clampIndex (allocationIndex s e) :=
  armOf_ticket_bound (clampIndex (allocationIndex s e)) t

/-- With an adaptive allocation of floor `f ≤ 1 / 2`, the propensity lies in
`[f, 1 - f]` for every evidence. -/
theorem allocation_within_floor_of_le_half {s : StudySpec} {f : Rat} (hf : f ≤ 1 / 2)
    (h : s.allocation = some (.adaptive f)) (e : Rat) :
    f ≤ propensity s e ∧ propensity s e ≤ 1 - f := by
  unfold propensity allocationIndex
  rw [h]
  simp only []
  have hN : (2 : Rat) ^ 53 = 9007199254740992 := by decide
  generalize hlo : (f * 2 ^ 53).ceil = lo
  generalize hhi : ((1 - f) * 2 ^ 53).floor = hi
  generalize hr : (e / (1 + e) * 2 ^ 53 + 1 / 2).floor = r
  have hlo2 : lo ≤ 2 ^ 52 :=
    hlo ▸ Rat.ceil_le_iff.mpr (by rw [hN]; show _ ≤ ((2 ^ 52 : Int) : Rat); grind)
  have hhi1 : 2 ^ 52 ≤ hi :=
    hhi ▸ Rat.le_floor_iff.mpr (by rw [hN]; show ((2 ^ 52 : Int) : Rat) ≤ _; grind)
  have hceil : f * 2 ^ 53 ≤ (lo : Rat) := hlo ▸ Rat.le_ceil
  have hfloor : (hi : Rat) ≤ (1 - f) * 2 ^ 53 := hhi ▸ Rat.floor_le _
  rw [← Rat.intCast_natCast, clampIndex_intCast]
  have hlo_le : (lo : Rat) ≤ ((max 1 (min (max lo (min hi r)) (2 ^ 53 - 1)) : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr (by omega)
  have hhi_ge : ((max 1 (min (max lo (min hi r)) (2 ^ 53 - 1)) : Int) : Rat) ≤ hi :=
    Rat.intCast_le_intCast.mpr (by omega)
  constructor
  · rw [Savi.Rational.le_div_iff (by rw [hN]; decide)]
    exact Rat.le_trans hceil hlo_le
  · rw [Savi.Rational.div_le_iff (by rw [hN]; decide)]
    exact Rat.le_trans hhi_ge hfloor

/-- Under a valid specification with an adaptive allocation of floor `f`, the
propensity lies in `[f, 1 - f]` for every evidence. -/
theorem allocation_within_floor {s : StudySpec} {f : Rat} (hs : s.Valid)
    (h : s.allocation = some (.adaptive f)) (e : Rat) :
    f ≤ propensity s e ∧ propensity s e ≤ 1 - f :=
  allocation_within_floor_of_le_half (Rat.le_of_lt (hs.floor f h).2) h e

end Savi
