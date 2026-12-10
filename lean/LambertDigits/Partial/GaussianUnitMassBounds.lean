import LambertDigits.Partial.GaussianUnitMassNumerics

/-! # The real-pi endpoints of the Gaussian finite certificate

These are unconditional bounds for the explicit finite product and its
explicit rational enlargement. The original arithmetic density is not
identified with this product in this file.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the computed ramified factor is exactly the first five series terms.
-/
theorem gaussianUnitTwoCutEq :
    gaussianUnitTwoCut = ∑ k ∈ range 5, (1 : ℚ) / 2^(3^k-1) := by
  norm_num [gaussianUnitTwoCut, Finset.sum_range_succ]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the computed inert
factor is exactly the first three series terms at each original prime.
-/
theorem gaussianUnitOddCutEq (p : ℕ) :
    gaussianUnitOddCut p = ∑ k ∈ range 3, (1 : ℚ) / (p : ℚ)^(2*(3^k-1)) := by
  norm_num [gaussianUnitOddCut, Finset.sum_range_succ]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact twenty-digit
pi bounds are consumed from Mathlib, with no numerical axiom.
-/
theorem gaussianPiBounds :
    (gaussianPiLower : ℝ) < Real.pi ∧ Real.pi < (gaussianPiUpper : ℝ) := by
  constructor
  · convert Real.pi_gt_d20 using 1 <;> norm_num [gaussianPiLower]
  · convert Real.pi_lt_d20 using 1 <;> norm_num [gaussianPiUpper]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), positivity of the
explicit denominator in the rational tail enlargement.
-/
theorem gaussianUnitTailAllowanceSmall :
    0 < (gaussianUnitTailAllowance : ℝ) ∧ (gaussianUnitTailAllowance : ℝ) < 1 := by
  norm_num [gaussianUnitTailAllowance]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the finite product
with the actual real pi exceeds the paper's lower decimal endpoint.
-/
theorem gaussianUnitFiniteLowerBound :
    (51471917 / 10^8 : ℝ) < (gaussianUnitFiniteFactor : ℝ) / Real.pi^2 := by
  have hF : (0 : ℝ) < gaussianUnitFiniteFactor := by
    exact_mod_cast gaussianUnitFiniteFactorPositive
  have hq : (51471917 / 10^8 : ℝ) <
      (gaussianUnitFiniteFactor : ℝ) / (gaussianPiUpper : ℝ)^2 := by
    have h := (Rat.cast_lt (K := ℝ)).2 gaussianUnitRationalLowerCertificate
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at h
    convert h using 1 <;> norm_num
  have hU : (0 : ℝ) < gaussianPiUpper := Real.pi_pos.trans gaussianPiBounds.2
  have hsq : Real.pi^2 < (gaussianPiUpper : ℝ)^2 := by
    nlinarith [gaussianPiBounds.2, Real.pi_pos]
  exact hq.trans (div_lt_div_of_pos_left hF (sq_pos_of_pos Real.pi_pos) hsq)

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the explicit
finite product with the actual real pi and the rational tail multiplier
is strictly below the paper's upper decimal endpoint.
-/
theorem gaussianUnitFiniteEnlargedUpperBound :
    (gaussianUnitFiniteFactor : ℝ) / Real.pi^2 / (1-(gaussianUnitTailAllowance : ℝ)) <
      (51471918 / 10^8 : ℝ) := by
  have hF : (0 : ℝ) < gaussianUnitFiniteFactor := by
    exact_mod_cast gaussianUnitFiniteFactorPositive
  have hq : (gaussianUnitFiniteFactor : ℝ) / (gaussianPiLower : ℝ)^2 /
      (1-(gaussianUnitTailAllowance : ℝ)) < (51471918 / 10^8 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 gaussianUnitRationalUpperCertificate
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at h
    convert h using 1 <;> norm_num
  have hlow : (0 : ℝ) < gaussianPiLower := by norm_num [gaussianPiLower]
  have hsq : (gaussianPiLower : ℝ)^2 < Real.pi^2 := by
    nlinarith [gaussianPiBounds.1, Real.pi_pos]
  have hden : 0 < 1-(gaussianUnitTailAllowance : ℝ) := by
    linarith [gaussianUnitTailAllowanceSmall.2]
  have hratio := div_lt_div_of_pos_left hF (sq_pos_of_pos hlow) hsq
  exact (div_lt_div_of_pos_right hratio hden).trans hq

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitTwoCutEq
#print axioms LambertDigits.Partial.gaussianUnitOddCutEq
#print axioms LambertDigits.Partial.gaussianPiBounds
#print axioms LambertDigits.Partial.gaussianUnitTailAllowanceSmall
#print axioms LambertDigits.Partial.gaussianUnitFiniteLowerBound
#print axioms LambertDigits.Partial.gaussianUnitFiniteEnlargedUpperBound
