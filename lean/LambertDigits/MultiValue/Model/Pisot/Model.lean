import LambertDigits.MultiValue.Model.Pisot.Parameters
import LambertDigits.Sieve.Endpoints
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.ModelConnection

/-! The genuine full signed multicolor coupling, retaining every class
at every positive and negative reading offset. -/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- the full signed coupling for all active values.
-/
abbrev multiplicativeCoupling (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) :=
  LambertDigits.Sieve.PrimeClasses.IntegerColorModelCoupling
    (multiplicativeN d Y) (multiplicativeLambda d Y)
    (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y)
    (multiplicativePrimes d Y) (multiplicativePrimeColor d Y) s

/-- colored sieve means are exactly the class-window
reciprocal sums, including zero means.
-/
theorem multiplicative_color_mean_eq (d : MultiValueData a) (Y : ℕ)
    (b : Fin rank) :
    LambertDigits.Sieve.PrimeClasses.colorMean (multiplicativePrimes d Y)
      (multiplicativePrimeColor d Y) b = multiplicativeModelMass d Y b := by
  unfold LambertDigits.Sieve.PrimeClasses.colorMean
  simp_rw [multiplicative_prime_color_eq_iff]
  rw [Finset.sum_coe_sort (multiplicativePrimes d Y)
    (fun p : ℕ => if p ∈ d.P b then (p : ℝ)⁻¹ else 0), ← Finset.sum_filter]
  rfl

#print axioms multiplicative_color_mean_eq
end LambertDigits.MultiValue.Model.Pisot
