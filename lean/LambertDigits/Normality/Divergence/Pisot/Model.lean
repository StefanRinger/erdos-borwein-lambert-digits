import LambertDigits.Normality.Divergence.Pisot.Parameters
import LambertDigits.Sieve.Endpoints
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.ModelConnection

/-! The exact full signed coupling type. Its existence is supplied later
by the original signed sieve theorem at the literal active parameters. -/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), the genuine full signed one-color coupling. -/
abbrev multiplicativeCoupling (d : MStarDataDiv a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) :=
  LambertDigits.Sieve.IntegerModelCoupling (multiplicativeN d Y) (multiplicativeLambda d Y)
    (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y)
    (multiplicativePrimes d Y) s

/-- Paper: thm:J (Theorem 7.1), nonnegative actual prime intensity. -/
theorem multiplicative_model_mass_nonneg (d : MStarDataDiv a) (Y : ℕ) :
    0 ≤ multiplicativeModelMass d Y := Exponential.ActiveParameters.mu_nonneg d Y

/-- Paper: thm:J (Theorem 7.1), the actual Poisson mean is the reciprocal prime sum. -/
theorem multiplicative_model_mass_eq_sum (d : MStarDataDiv a) (Y : ℕ) :
    multiplicativeModelMass d Y =
      ∑ p ∈ multiplicativePrimes d Y, (p : ℝ)⁻¹ := by
  rw [multiplicative_primes_eq_reference]
  exact Exponential.ActiveParameters.mu_eq_sum d Y

#print axioms multiplicative_model_mass_eq_sum
end LambertDigits.Normality.Divergence.Pisot
