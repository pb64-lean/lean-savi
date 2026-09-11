import Savi
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian

/-!
Checks that the Mathlib module roots the theory imports were materialized from
the official cache and elaborate next to the facade.
-/

open MeasureTheory in
example {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    {f : ℕ → Ω → ℝ} (h : Supermartingale f F μ) : Submartingale (-f) F μ :=
  h.neg

def main : IO UInt32 := do
  IO.println "PASS: Mathlib cache materialized"
  return 0
