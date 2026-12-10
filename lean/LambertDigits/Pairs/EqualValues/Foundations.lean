import LambertDigits.Arithmetic.Model.Foundations
import LambertDigits.Arithmetic.Model.MinusFoundations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite gap fibers and the summable EPS kernel

Every counting set has **both** sources in `[1, floor x]`.
The truncated natural-number subtraction in the minus case is resolved
only in the elementary collision identities.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Sources of a collision at a fixed positive gap. -/
def gapSet (h : ℕ → ℕ) (x : ℝ) (k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => n + k ≤ ⌊x⌋₊ ∧ h n = h (n + k)

def gapPlus (x : ℝ) (k : ℕ) : ℕ := (gapSet LambertDigits.Arithmetic.Model.hPlus x k).card

def gapMinus (x : ℝ) (k : ℕ) : ℕ := (gapSet LambertDigits.Arithmetic.Model.hMinus x k).card

/-- An Euler weight with an elementary linear prefix mean. -/
def primeWeight (B : ℝ) (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (1 + B / (p : ℝ))

/-- The positive decreasing telescoping kernel; only `k ≥ 1` is used. -/
def collisionKernel (R : ℝ) (k : ℕ) : ℝ :=
  R / ((R + (k : ℝ)) * (R + (k : ℝ) + 1))

/-- The local width is explicit, rather than an arbitrary scale witness. -/
def epsScale (x : ℝ) : ℝ := Real.sqrt (Real.log (Real.log x)) + 1

end LambertDigits.Pairs.EqualValues
