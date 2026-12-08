import Pg.Types.Digits

/-!
# Integers as decimal text

Integers rendered as decimal digit strings, signed with `-` when negative,
and read back, over pg-lean's digit substrate, whose round trip is proved
there. The numerators and denominators of the rationals in the
`specification` column travel in this form.
-/

namespace Savi.Store.Decimal

/-- The decimal digits of an integer, signed with `-` when negative. -/
def int (i : Int) : List Char :=
  if i < 0 then '-' :: Pg.natDigits i.natAbs else Pg.natDigits i.natAbs

/-- An integer from its decimal digits, signed with `-`; `none` on anything
else. -/
def int? : List Char → Option Int
  | [] => none
  | c :: rest =>
    if c = '-' then (Pg.natOfDigitsFull rest).map fun n => -Int.ofNat n
    else (Pg.natOfDigitsFull (c :: rest)).map Int.ofNat

/-- A natural number from decimal digits only. -/
def nat? (l : List Char) : Option Nat := Pg.natOfDigitsFull l

/-- The digits of a natural number read back as that number. -/
theorem nat?_natDigits (n : Nat) : nat? (Pg.natDigits n) = some n :=
  Pg.natOfDigitsFull_natDigits n

/-- The signed digits of an integer read back as that integer. -/
theorem int?_int (i : Int) : int? (int i) = some i := by
  unfold int
  split
  · rename_i h
    rw [int?, ite_eq_left rfl, Pg.natOfDigitsFull_natDigits, Option.map_some, Int.ofNat_eq_natCast]
    congr 1
    omega
  · rename_i h
    cases hd : Pg.natDigits i.natAbs with
    | nil => exact absurd hd (Pg.natDigits_ne_nil _)
    | cons c t =>
      have hc : c ≠ '-' := by
        intro hc
        have hdigit := Pg.isAsciiDigit_of_mem_natDigits i.natAbs c (hd ▸ List.mem_cons_self)
        rw [hc] at hdigit
        exact absurd hdigit (by decide)
      rw [int?, ite_eq_right hc, ← hd, Pg.natOfDigitsFull_natDigits, Option.map_some, Int.ofNat_eq_natCast]
      congr 1
      omega

/-- The decimal text of an integer. -/
def string (i : Int) : String := String.ofList (int i)

/-- An integer from its decimal text; `none` on anything else. -/
def parse? (s : String) : Option Int := int? s.toList

/-- The decimal text of an integer parses back as that integer. -/
theorem parse?_string (i : Int) : parse? (string i) = some i := by
  unfold parse? string
  rw [String.toList_ofList]
  exact int?_int i

end Savi.Store.Decimal
