import LambertDigits.Arithmetic.Model.MertensRate

/-! The two original real-scale formulas of Equation (the corresponding statement).
-/

noncomputable section
open Finset
open scoped BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: prime:mertens (Equation (the corresponding statement)), the reciprocal-prime formula
with its literal O(1/log x) remainder on real scales.
-/
theorem primeReciprocalMertensRate :
    ∃ B K : ℝ, 0 < K ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |LambertDigits.Arithmetic.Model.primeReciprocal x - Real.log (Real.log x) - B| ≤ K / Real.log x :=
  LambertDigits.Arithmetic.Model.mertens_rate_threshold

/-- Paper: prime:mertens (Equation (the corresponding statement)), the full real-scale Euler
product bounds including the compact initial range.
-/
theorem primeEulerProductMertensBounds :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c / Real.log x ≤ (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ∧
        (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ≤ 1 / Real.log x :=
  LambertDigits.Arithmetic.Model.mertens_product_A1

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.primeReciprocalMertensRate
#print axioms LambertDigits.Foundations.Analytic.primeEulerProductMertensBounds
