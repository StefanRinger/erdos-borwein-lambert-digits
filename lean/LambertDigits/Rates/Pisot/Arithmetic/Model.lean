import LambertDigits.Rates.Pisot.Arithmetic.Parameters
import LambertDigits.Sieve.Endpoints
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.ModelConnection

/-! The exact full signed coupling type. Its existence is supplied later
by the original signed sieve theorem at the literal active parameters. -/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- The genuine full signed one-color coupling. -/
abbrev multiplicativeCoupling (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) :=
  LambertDigits.Sieve.IntegerModelCoupling (multiplicativeN d padding Y) (multiplicativeLambda d padding Y)
    (frameworkModulus (multiplicativeD d padding Y)) (multiplicativeShifts d padding Y)
    (multiplicativePrimes d padding Y) s

end LambertDigits.Rates.Pisot.Arithmetic
