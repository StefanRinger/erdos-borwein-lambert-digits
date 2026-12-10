import LambertDigits.Arithmetic.Model.Foundations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The literal nonlinear shift in Corollary
-/
noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
nonnegative floor power applied to a prime-factor count. -/
def powerValue (alpha : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ)^alpha⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
nonlinear source shift, using the existing distinct-prime count omega. -/
def powerOmegaShift (alpha : ℝ) (n : ℕ) : ℕ :=
  powerValue alpha (LambertDigits.Arithmetic.Model.omega n)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the bounded
exponent fibre of the actual floor-power map, including exponent zero. -/
def powerValueFiber (alpha : ℝ) (K b : ℕ) : Finset ℕ :=
  (range (K+1)).filter (fun k => powerValue alpha k=b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
floor-power map is monotone for every nonnegative exponent. -/
theorem powerValueMonotone {alpha : ℝ} (ha : 0 ≤ alpha) : Monotone (powerValue alpha) := by
  intro m n hmn
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn) ha)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerValueMonotone
