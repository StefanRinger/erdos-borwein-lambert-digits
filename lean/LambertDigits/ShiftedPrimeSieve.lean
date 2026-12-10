import LambertDigits.Primes.Shifted.ShiftedMoments
import LambertDigits.Primes.Shifted.RealScales

/-! # The complete sieve inputs for shifted prime indices -/

noncomputable section
open LambertDigits.Primes.Shifted

namespace LambertDigits

/-- `lem:ew`: the three-class theorem with the printed
exponent and real counting scales. The nonnegative reciprocal-tail
hypothesis is expressed by its equivalent bounds on all finite tails.
-/
theorem erdos_wagstaff_multiples_rate {S : Set ℕ} {ε : ℝ}
    (hε : 0 < ε) (hεU : ε ≤ 1/2)
    (hcount : HasLogCountingBound S) (hrare : HasRareSmallOmega S ε) :
    HasRealMultiplesRate S (ε^2/12) :=
  (erdosWagstaff_multiples_rate hε hεU hcount hrare).to_real (by positivity)

/-- `lem:shifted-omega`: the uniform prime-factor count and
the rare-small-factor tail for every nonzero integral shift.
-/
theorem shifted_prime_factor_bounds (s : ℤ) (hs : s ≠ 0) :
    HasShiftedOmegaBound s ∧
      HasLogCountingBound (positiveShiftedPrimes s) ∧
      HasRareSmallOmega (positiveShiftedPrimes s) (1/4) :=
  ⟨shifted_primes_omega_bound s hs, shifted_primes_hasLogCountingBound s,
    shifted_primes_rare_small s hs⟩

/-- `cor:pisot-prime-shifts`: every nonzero shifted-prime
indicator satisfies the printed whole divisor-tail moment condition.
-/
theorem shifted_prime_divisor_moment (s : ℤ) (hs : s ≠ 0)
    {α : ℝ} (hα : 0 < α) (hαbound : α < 1/384) :
    LambertDigits.Divisors.HasUniformTailMoment
      (indicatorCoefficients (positiveShiftedPrimes s)) α :=
  shifted_primes_hasUniformTailMoment s hs hα hαbound

end LambertDigits

#print axioms LambertDigits.erdos_wagstaff_multiples_rate
#print axioms LambertDigits.shifted_prime_factor_bounds
#print axioms LambertDigits.shifted_prime_divisor_moment
