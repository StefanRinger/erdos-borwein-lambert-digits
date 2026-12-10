import LambertDigits.Primes.Shifted.ShiftedOmega
import LambertDigits.Primes.Shifted.RareShiftedTail
import LambertDigits.Primes.Shifted.ShiftedCounting
import LambertDigits.Primes.Shifted.ErdosWagstaff
import LambertDigits.Primes.Shifted.RateToMoment

/-! # The whole divisor-tail moment for shifted primes

Every nonzero integral shift satisfies the unconditional sieve inputs.
The three-class rate has exponent 1/192, so every moment exponent
strictly between zero and 1/384 is available.
-/

noncomputable section

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the positive shifted primes satisfy
the rare-small-factor hypothesis with exponent one quarter.
-/
theorem shifted_primes_rare_small (s : ℤ) (hs : s ≠ 0) :
    HasRareSmallOmega (positiveShiftedPrimes s) (1/4) :=
  shifted_omega_implies_rare_small s (shifted_primes_omega_bound s hs)

/-- `cor:pisot-prime-shifts`: the complete three-class
multiples estimate for every nonzero integral shift.
-/
theorem shifted_primes_multiples_rate (s : ℤ) (hs : s ≠ 0) :
    HasMultiplesRate (positiveShiftedPrimes s) (1/192) := by
  have h := erdosWagstaff_multiples_rate (S := positiveShiftedPrimes s)
    (ε := (1/4 : ℝ)) (by norm_num) (by norm_num)
    (shifted_primes_hasLogCountingBound s) (shifted_primes_rare_small s hs)
  norm_num at h ⊢
  exact h

/-- `cor:pisot-prime-shifts`: the whole positive divisor-tail
moment for the actual indicator of the positive shifted primes.
-/
theorem shifted_primes_hasLargeDivisorMoment (s : ℤ) (hs : s ≠ 0)
    {α : ℝ} (hα : 0 < α) (hαbound : α < 1/384) :
    LambertDigits.Divisors.HasLargeDivisorMoment
      (indicatorCoefficients (positiveShiftedPrimes s)) α := by
  apply hasLargeDivisorMoment_of_multiples_rate
    (shifted_primes_multiples_rate s hs) hα
  norm_num
  exact hαbound

/-- `cor:pisot-prime-shifts`: the same conclusion for the
literal real-prefix supremum moment condition printed in the paper.
-/
theorem shifted_primes_hasUniformTailMoment (s : ℤ) (hs : s ≠ 0)
    {α : ℝ} (hα : 0 < α) (hαbound : α < 1/384) :
    LambertDigits.Divisors.HasUniformTailMoment
      (indicatorCoefficients (positiveShiftedPrimes s)) α :=
  (LambertDigits.Divisors.hasUniformTailMoment_iff _ _).mpr
    (shifted_primes_hasLargeDivisorMoment s hs hα hαbound)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.shifted_primes_rare_small
#print axioms LambertDigits.Primes.Shifted.shifted_primes_multiples_rate
#print axioms LambertDigits.Primes.Shifted.shifted_primes_hasLargeDivisorMoment
#print axioms LambertDigits.Primes.Shifted.shifted_primes_hasUniformTailMoment
