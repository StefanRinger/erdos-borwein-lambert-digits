import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.PrimeCounting

/-! # Exact finite arithmetic for the Gaussian unit-mark mass

This module verifies the actual P=500 finite product from Equation
and its rational enlargement. Identification with the original arithmetic
unit-mark density and the infinite-product tail estimate remain separate.
No approximation of an unknown target mass is assumed here.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact inert rational primes up to the computational cutoff 500.
-/
def gaussianInertPrimes500 : Finset ℕ := {3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499}

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the finite prime list
is exactly the set selected by the original congruence and cutoff.
-/
theorem gaussianInertPrimes500Exact :
    gaussianInertPrimes500 = ((500 : ℕ).primesLE.filter (fun p => p % 4 = 3)) := by
  decide

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the ramified factor
through exponent 80, corresponding to k=0,...,4.
-/
def gaussianUnitTwoCut : ℚ :=
  1 + 1 / 2^2 + 1 / 2^8 + 1 / 2^26 + 1 / 2^80

/-- Paper: eq:gaussian-unit-mass (Equation G.6), each inert factor
through exponent 16, corresponding to k=0,1,2.
-/
def gaussianUnitOddCut (p : ℕ) : ℚ :=
  1 + 1 / (p : ℚ)^4 + 1 / (p : ℚ)^16

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact finite
numerator including the factor four and every inert prime at most 500.
-/
def gaussianUnitFiniteFactor : ℚ :=
  4 * gaussianUnitTwoCut * ∏ p ∈ gaussianInertPrimes500, gaussianUnitOddCut p

/-- Paper: eq:gaussian-unit-mass (Equation G.6), a rational allowance
for the product tail 2/(3P^3) and the finite local truncation tails.
-/
def gaussianUnitTailAllowance : ℚ := 2 / (3 * 500^3) + 1 / 3^46

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the lower endpoint
provided by Mathlib's verified twenty-decimal pi enclosure.
-/
def gaussianPiLower : ℚ := 314159265358979323846 / 10^20

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the upper endpoint
provided by Mathlib's verified twenty-decimal pi enclosure.
-/
def gaussianPiUpper : ℚ := 314159265358979323847 / 10^20

/-- Paper: eq:gaussian-unit-mass (Equation G.6), strictly positive
finite factors; this assertion is independent of the product identity.
-/
theorem gaussianUnitFiniteFactorPositive : 0 < gaussianUnitFiniteFactor := by
  unfold gaussianUnitFiniteFactor gaussianUnitTwoCut gaussianUnitOddCut
  positivity

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact finite
rational product already lies above the required decimal lower bound.
-/
theorem gaussianUnitRationalLowerCertificate :
    (51471917 / 10^8 : ℚ) < gaussianUnitFiniteFactor / gaussianPiUpper^2 := by
  norm_num [gaussianUnitFiniteFactor, gaussianUnitTwoCut, gaussianUnitOddCut,
    gaussianInertPrimes500, gaussianPiUpper]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the actual finite
product with the rational tail enlargement remains below the required upper bound.
-/
theorem gaussianUnitRationalUpperCertificate :
    gaussianUnitFiniteFactor / gaussianPiLower^2 / (1-gaussianUnitTailAllowance) <
      (51471918 / 10^8 : ℚ) := by
  norm_num [gaussianUnitFiniteFactor, gaussianUnitTwoCut, gaussianUnitOddCut,
    gaussianInertPrimes500, gaussianPiLower, gaussianUnitTailAllowance]

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianInertPrimes500Exact
#print axioms LambertDigits.Partial.gaussianUnitFiniteFactorPositive
#print axioms LambertDigits.Partial.gaussianUnitRationalLowerCertificate
#print axioms LambertDigits.Partial.gaussianUnitRationalUpperCertificate
