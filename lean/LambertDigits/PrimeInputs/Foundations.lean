import LambertDigits.Collision.Foundations
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.PrimeCounting

/-!
# The distance used in TT 3.1(ii)

All characters are Mathlib Dirichlet characters. The modulus is positive;
primitive characters are not assumed. `M` is the real infimum of the
explicit distances actually written out, not a free parameter.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- `n^(it)` at the positive natural arguments of the prime sums. -/
def archPhase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- A summand of `𝔻²`, with exactly the conjugation in the literature definition. -/
def distanceSummand (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : ℕ) : ℝ :=
  (1 - (g p * star (χ (p : ZMod q) * archPhase t p)).re) / (p : ℝ)

/-- The finite sum over all primes `p ≤ Z`, without a lower cutoff. -/
def distanceSquare (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t Z : ℝ) : ℝ :=
  ∑ p ∈ (⌊Z⌋₊).primesLE, distanceSummand g χ t p

/-- The nonnegative square root in the literature definition of `𝔻`. -/
def pretentiousDistance (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t Z : ℝ) : ℝ := Real.sqrt (distanceSquare g χ t Z)

/-- All values in the infimum: `|t| ≤ Z`, `1 ≤ q ≤ Q`, and every character modulo q. -/
def distanceValues (g : ℕ → ℂ) (Z Q : ℝ) : Set ℝ :=
  {d | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Z ∧
      d = distanceSquare g χ t Z}

/-- TT `M(g; Z,Q)`, with a real modulus bound, equivalently its floor. -/
def M (g : ℕ → ℂ) (Z Q : ℝ) : ℝ := sInf (distanceValues g Z Q)

/-- The modulus bound in the published theorem. -/
def modulusBound (X : ℝ) : ℝ := (Real.log X) ^ (1 / 125 : ℝ)

/-- The open/closed character-weighted reciprocal-prime sum (3.59). -/
def primeBlockSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a b : ℝ) : ℂ :=
  ∑ p ∈ (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ)),
    (χ (p : ZMod q) * archPhase t p) / (p : ℂ)

/-- The logarithmically weighted prime coefficient, zero at nonprimes. -/
def primeLogCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) else 0

/-- The character-weighted Chebyshev θ sum. -/
def primeLogSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, primeLogCoeff χ n

/-- The weight in Abel partial summation for the reciprocal-prime sum. -/
def primeAbelWeight (t x : ℝ) : ℂ :=
  Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I) /
    ((x : ℂ) * (Real.log x : ℂ))

/-- The lower endpoint of the long block in (3.59). -/
def blockLowerBound (X : ℝ) : ℝ := Real.exp ((Real.log X) ^ (3 / 4 : ℝ))

/-- The lower endpoint for the middle principal-character case. -/
def meanLowerBound (X : ℝ) : ℝ := Real.exp ((Real.log X) ^ (1 / 2 : ℝ))

/-- The upper endpoint in the elementary principal-character case. -/
def smallUpperBound (X : ℝ) : ℝ := Real.exp ((Real.log X) ^ (1 / 4 : ℝ))

/-- The fixed prime-value condition of Proposition; higher powers are unrestricted.
-/
def primeValueHypothesis (A X : ℝ) (g : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  LambertDigits.Collision.OneBoundedMultiplicative g ∧
  (∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
    (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase ϑ) ∧
  LambertDigits.Collision.distanceOfIntegers
    ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ

end LambertDigits.PrimeInputs
