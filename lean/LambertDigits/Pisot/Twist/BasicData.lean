import LambertDigits.Pisot.Transfer.LambertIdentity
import LambertDigits.NumberFields.Quadratic.Definitions

/-! # Coefficient and prime-kernel data of Theorem and Corollary

All scalar series use positive indices. Periodic functions are defined on
the integers, including zero and negative arguments.
-/

noncomputable section
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

def ReducedNonzero (k₀ : ℕ) (χ : ℤ → ℤ) : Prop :=
  ∀ r : ℤ, Int.gcd r (k₀ : ℤ) = 1 → χ r ≠ 0

def twistCoefficients (χ : ℤ → ℤ) (f c : ℕ → ℤ) (π : ℤ → ℤ)
    (n : ℕ) : ℤ :=
  χ (n : ℤ) * f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n + π (n : ℤ)

def twistSeries (β : ℝ) (χ : ℤ → ℤ) (f c : ℕ → ℤ) (π : ℤ → ℤ) : ℝ :=
  LambertDigits.Pisot.Geometry.betaSeries β (twistCoefficients χ f c π)

def primeTwistSeries (β : ℝ) (χ : ℤ → ℤ) (f : ℕ → ℤ) : ℝ :=
  LambertDigits.Pisot.Geometry.betaSeries β
    (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n)

def PrimeReciprocalDivergence (A : Set ℕ) : Prop :=
  ¬ Summable (fun p : ℕ => if p ∈ A then (p : ℝ)⁻¹ else 0)

def oddPrimes (A : Set ℕ) : Set ℕ := A \ {2}

def chiOdd (z : ℤ) : ℤ := if Odd z then 1 else 0

def chiFour (z : ℤ) : ℤ := ZMod.χ₄ (z : ZMod 4)

def chiAlt (z : ℤ) : ℤ := if Odd z then 1 else -1

def primeTwoCorrection (A : Set ℕ) (z : ℤ) : ℤ :=
  if 2 ∈ A then (if z % 4 = 2 then 1 else if z % 4 = 0 then -1 else 0) else 0

def primeOddCount (A : Set ℕ) : ℕ → ℤ :=
  LambertDigits.Averages.stronglyAdditiveCompanion
    (fun p => if p ∈ oddPrimes A then 1 else 0)

def primeFourFunction (A : Set ℕ) : ℕ → ℤ :=
  LambertDigits.Averages.stronglyAdditiveCompanion
    (fun p => if p ∈ oddPrimes A then LambertDigits.NumberFields.Quadratic.chi4AF p else 0)

def primeMinusSeries (β : ℝ) (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
    (1 : ℝ) / (β ^ (p : ℕ) - (β ^ (p : ℕ))⁻¹) else 0

def primePlusKernelSeries (β : ℝ) (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
    (1 : ℝ) / (β ^ (p : ℕ) + (β ^ (p : ℕ))⁻¹) else 0

def primePlusSeries (β : ℝ) (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ A then (1 : ℝ) / (β ^ (p : ℕ) + 1) else 0

end LambertDigits.Pisot.Twist
