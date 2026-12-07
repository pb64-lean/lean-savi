import Savi.Theory
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian

/-!
Checks that the theory barrel and its two Mathlib module roots elaborate together.
-/

open MeasureTheory in
example {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    {f : ℕ → Ω → ℝ} (h : Supermartingale f F μ) : Submartingale (-f) F μ :=
  h.neg

def main : IO UInt32 := do
  IO.println "PASS: Mathlib cache materialized"
  return 0
