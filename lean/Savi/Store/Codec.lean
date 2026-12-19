import Savi.Store.Basic
import Savi.Store.Hex
import Pg.Types.Numeric

/-!
# Codecs between the runtime's values and the schema's column values

Exact rationals as pairs of `numeric` columns, through PostgreSQL's own
base-10000 representation of an integer; naturals and tickets as `bigint`
and `integer` columns; and the enumerated columns `status`, `arm` and
`decision` as the runtime's `Status`, `Arm` and `Decision`. Every codec comes
with the round trip from a value the runtime writes.
-/

namespace Savi.Store.Codec

/-! ### Naturals as base-10000 groups, PostgreSQL's numeric representation -/

private def groupsAux (n : Nat) (suffix : List UInt16) : List UInt16 :=
  if n = 0 then suffix else groupsAux (n / 10000) (UInt16.ofNat (n % 10000) :: suffix)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The base-10000 groups of `n`, most significant first; `[]` for `0`. -/
def groups (n : Nat) : List UInt16 := groupsAux n []

/-- PostgreSQL permits up to 131,072 decimal digits before the decimal point. -/
def maxNumericGroups : Nat := 32768

/-- The value of groups read most significant first. -/
def natOfGroups (l : List UInt16) : Nat := l.foldl (fun acc g => acc * 10000 + g.toNat) 0

/-- Appending one group multiplies the value by 10000 and adds the group. -/
theorem natOfGroups_append (l : List UInt16) (g : UInt16) :
    natOfGroups (l ++ [g]) = natOfGroups l * 10000 + g.toNat := by
  simp [natOfGroups, List.foldl_append]

/-- Reading the groups of `n` followed by `suffix` folds the suffix starting at `n`. -/
private theorem natOfGroups_aux (n : Nat) (suffix : List UInt16) :
    natOfGroups (groupsAux n suffix) = suffix.foldl (fun acc g => acc * 10000 + g.toNat) n := by
  induction n using Nat.strongRecOn generalizing suffix with
  | _ n ih =>
    by_cases h : n = 0
    · subst n
      rw [groupsAux, ite_eq_left rfl]
      rfl
    · rw [groupsAux, ite_eq_right h, ih (n / 10000) (Nat.div_lt_self (by omega) (by decide)),
        List.foldl_cons, UInt16.toNat_ofNat_of_lt' (by show n % 10000 < 65536; omega)]
      congr 1
      omega

/-- The groups of a natural number read back as that number. -/
theorem natOfGroups_groups (n : Nat) : natOfGroups (groups n) = n := natOfGroups_aux n []

/-- A positive natural number has at least one group. -/
theorem length_groups_pos {n : Nat} (h : 0 < n) : 0 < (groups n).length := by
  cases hg : groups n with
  | nil =>
    have hn := natOfGroups_groups n
    rw [hg] at hn
    exact False.elim (Nat.ne_of_gt h hn.symm)
  | cons => simp

/-- The numeric value of a natural number: its groups, weight one less than
their count, no display scale. -/
def numericOfNat (n : Nat) : Pg.PgNumeric :=
  let ds := (groups n).toArray
  ⟨false, ds, (ds.size : Int) - 1, 0, none⟩

/-- The numeric value of an integer: the sign and the numeric value of its
magnitude. -/
def numericOfInt (i : Int) : Pg.PgNumeric :=
  let ds := (groups i.natAbs).toArray
  ⟨Decidable.decide (i < 0), ds, (ds.size : Int) - 1, 0, none⟩

/-- The integer a finite numeric value denotes, when it denotes one: the
groups up to the weight read as a natural number, scaled by 10000 for every
group the weight names beyond those present, and signed; `none` for a
special value or for one with a nonzero group past the weight, which is
fractional. -/
def intOfNumeric (x : Pg.PgNumeric) : Option Int :=
  match x.special with
  | some _ => none
  | none =>
    let ds := x.digits.toList
    if x.weight + 1 < 0 then
      if ds.all (· == 0) then some 0 else none
    else
      let k := (x.weight + 1).toNat
      if (ds.drop k).all (· == 0) then
        let m := natOfGroups (ds.take k) * 10000 ^ (k - (ds.take k).length)
        some (if x.neg then -(m : Int) else (m : Int))
      else none

/-- The numeric value of the groups of a natural number, with either sign,
denotes that number with that sign. -/
theorem intOfNumeric_mk (n : Nat) (neg : Bool) :
    intOfNumeric ⟨neg, (groups n).toArray, ((groups n).length : Int) - 1, 0, none⟩ =
      some (if neg then -(n : Int) else (n : Int)) := by
  have hk : ((groups n).length : Int) - 1 + 1 = (groups n).length := by omega
  have hneg : ¬ (((groups n).length : Int) < 0) := by omega
  simp only [intOfNumeric, hk, hneg, ite_false, ite_true, Int.toNat_natCast, List.drop_length,
    List.take_length, List.all_nil, Nat.sub_self, Nat.pow_zero, Nat.mul_one, natOfGroups_groups]

/-- The numeric value of a natural number denotes that number. -/
theorem intOfNumeric_numericOfNat (n : Nat) : intOfNumeric (numericOfNat n) = some (n : Int) := by
  simpa [numericOfNat] using intOfNumeric_mk n false

/-- The numeric value of an integer denotes that integer. -/
theorem intOfNumeric_numericOfInt (i : Int) : intOfNumeric (numericOfInt i) = some i := by
  unfold numericOfInt
  simp only [List.size_toArray]
  rw [intOfNumeric_mk]
  congr 1
  split
  · rename_i h
    have hi : i < 0 := by simpa using h
    omega
  · rename_i h
    have hi : ¬ i < 0 := by simpa using h
    omega

/-! ### Rationals as numerator and denominator pairs -/

/-- A rational as its reduced numerator and denominator. -/
def ratToPair (q : Rat) : Pg.PgNumeric × Pg.PgNumeric := (numericOfInt q.num, numericOfNat q.den)

/-- The rational of a numerator and a positive denominator; `none` when
either column is not an integer or the denominator is not positive. -/
def ratOfPair (num den : Pg.PgNumeric) : Option Rat :=
  match intOfNumeric num, intOfNumeric den with
  | some n, some d => if 0 < d then some (mkRat n d.toNat) else none
  | _, _ => none

/-- The pair of a rational reads back as that rational. -/
theorem ratOfPair_ratToPair (q : Rat) : ratOfPair (ratToPair q).1 (ratToPair q).2 = some q := by
  simp only [ratToPair, ratOfPair, intOfNumeric_numericOfInt, intOfNumeric_numericOfNat]
  have hpos : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  rw [ite_eq_left hpos, Int.toNat_natCast, Rat.mkRat_self]

/-! ### Fixed-width integers -/

/-- A natural number below `2^63` as an `Int64`; `none` beyond. -/
def int64OfNat? (n : Nat) : Option Int64 := if n < 2 ^ 63 then some (Int64.ofNat n) else none

/-- A nonnegative `Int64` as a natural number; `none` when negative. -/
def natOfInt64? (i : Int64) : Option Nat := if 0 ≤ i.toInt then some i.toInt.toNat else none

/-- The `Int64` of a natural number below `2^63` reads back as that number. -/
theorem natOfInt64?_ofNat {n : Nat} (h : n < 2 ^ 63) : natOfInt64? (Int64.ofNat n) = some n := by
  unfold natOfInt64?
  rw [Int64.toInt_ofNat_of_lt h, ite_eq_left (by omega), Int.toNat_natCast]

/-- A natural number below `2^31` as an `Int32`; `none` beyond. -/
def int32OfNat? (n : Nat) : Option Int32 := if n < 2 ^ 31 then some (Int32.ofNat n) else none

/-- A nonnegative `Int32` as a natural number; `none` when negative. -/
def natOfInt32? (i : Int32) : Option Nat := if 0 ≤ i.toInt then some i.toInt.toNat else none

/-- The `Int32` of a natural number below `2^31` reads back as that number. -/
theorem natOfInt32?_ofNat {n : Nat} (h : n < 2 ^ 31) : natOfInt32? (Int32.ofNat n) = some n := by
  unfold natOfInt32?
  rw [Int32.toInt_ofNat_of_lt h, ite_eq_left (by omega), Int.toNat_natCast]

end Savi.Store.Codec

namespace Savi

/-- A ticket as the `bigint` column value. -/
def Ticket.toInt64 (t : Ticket) : Int64 := Int64.ofNat t.value

/-- A ticket from a column value in `[0, 2^53)`; `none` outside. -/
def Ticket.ofInt64? (i : Int64) : Option Ticket :=
  match Store.Codec.natOfInt64? i with
  | some n => if h : n < 2 ^ 53 then some ⟨n, h⟩ else none
  | none => none

/-- The column value of a ticket reads back as that ticket. -/
theorem Ticket.ofInt64?_toInt64 (t : Ticket) : Ticket.ofInt64? t.toInt64 = some t := by
  unfold Ticket.ofInt64? Ticket.toInt64
  rw [Store.Codec.natOfInt64?_ofNat (Nat.lt_trans t.lt (by decide))]
  simp [t.lt]

/-! ### Enumerated columns -/

/-- An arm as the `arm` column value. -/
def Arm.toDb : Arm → SaviDb.Types.SaviArm
  | .baseline => .baseline
  | .candidate => .candidate

/-- An arm from the `arm` column value. -/
def Arm.ofDb : SaviDb.Types.SaviArm → Arm
  | .baseline => .baseline
  | .candidate => .candidate

/-- The column value of an arm reads back as that arm. -/
theorem Arm.ofDb_toDb (a : Arm) : Arm.ofDb (Arm.toDb a) = a := by
  cases a <;> rfl

/-- Every `arm` column value is the column value of the arm it reads as. -/
theorem Arm.toDb_ofDb (a : SaviDb.Types.SaviArm) : Arm.toDb (Arm.ofDb a) = a := by
  cases a <;> rfl

/-- A status as the `status` column value. -/
def Status.toDb : Status → SaviDb.Types.SaviStudyStatus
  | .active => .active
  | .terminal => .terminal

/-- A status from the `status` column value. -/
def Status.ofDb : SaviDb.Types.SaviStudyStatus → Status
  | .active => .active
  | .terminal => .terminal

/-- The column value of a status reads back as that status. -/
theorem Status.ofDb_toDb (s : Status) : Status.ofDb (Status.toDb s) = s := by
  cases s <;> rfl

/-- Every `status` column value is the column value of the status it reads
as. -/
theorem Status.toDb_ofDb (s : SaviDb.Types.SaviStudyStatus) : Status.toDb (Status.ofDb s) = s := by
  cases s <;> rfl

/-- The label of a decision, the `decision` column value: `vetoed` loses its
failing names, which the verdicts of the deciding row carry
(`Decision.ofLabel`). -/
def Decision.toLabel : Decision → SaviDb.Types.SaviDecision
  | .continue => .continue
  | .rejectNull => .rejectNull
  | .vetoed _ => .vetoed
  | .exhausted => .exhausted

/-- The failing names of a decision: those of `vetoed`, none otherwise. -/
def Decision.failing : Decision → List String
  | .vetoed failing => failing
  | _ => []

/-- A decision from its label and the failing names of the deciding row's
verdicts: `vetoed` with those names, every other label as itself. -/
def Decision.ofLabel (label : SaviDb.Types.SaviDecision) (failing : List String) : Decision :=
  match label with
  | .continue => .continue
  | .rejectNull => .rejectNull
  | .vetoed => .vetoed failing
  | .exhausted => .exhausted

/-- The label and failing names of a decision read back as that decision. -/
theorem Decision.ofLabel_toLabel (d : Decision) : Decision.ofLabel d.toLabel d.failing = d := by
  cases d <;> rfl

/-- A decision read from a label has that label. -/
theorem Decision.toLabel_ofLabel (label : SaviDb.Types.SaviDecision) (failing : List String) :
    (Decision.ofLabel label failing).toLabel = label := by
  cases label <;> rfl

/-- The failing names of verdicts: the names of those that do not hold, in
order. -/
def failingOf (verdicts : List Verdict) : List String :=
  (verdicts.filter fun v => !v.holds).map Verdict.name

end Savi
