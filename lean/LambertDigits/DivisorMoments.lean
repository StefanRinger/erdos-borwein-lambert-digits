import LambertDigits.Primes.Shifted.RateToMoment
import LambertDigits.Primes.Shifted.RealScales

/-! # The whole divisor-tail moment from a multiples estimate -/

noncomputable section
open LambertDigits.Primes.Shifted LambertDigits.Divisors

namespace LambertDigits

/-- `lem:rate-to-moment`: the printed real-scale multiples
bound implies the printed real-prefix supremum moment condition, for
every exponent in the stated open range.
-/
theorem divisor_tail_moment_of_multiples_rate {S : Set ℕ} {c α : ℝ}
    (hS : HasRealMultiplesRate S c) (hα : 0 < α) (hαc : α < min c 1 / 2) :
    HasUniformTailMoment (indicatorCoefficients S) α :=
  hasUniformTailMoment_of_multiples_rate hS.to_nat hα hαc

/-- `lem:rate-to-moment`: the equivalent natural-prefix
input, directly usable with the finite sieve estimates.
-/
theorem divisor_tail_moment_of_natural_multiples_rate {S : Set ℕ} {c α : ℝ}
    (hS : HasMultiplesRate S c) (hα : 0 < α) (hαc : α < min c 1 / 2) :
    HasUniformTailMoment (indicatorCoefficients S) α :=
  hasUniformTailMoment_of_multiples_rate hS hα hαc

end LambertDigits

#print axioms LambertDigits.divisor_tail_moment_of_multiples_rate
#print axioms LambertDigits.divisor_tail_moment_of_natural_multiples_rate
