import LambertDigits.ShiftedPrimeSieve
import LambertDigits.Primes.Shifted.OmegaRealScales
import LambertDigits.Primes.Shifted.CountingRealScales
import LambertDigits.Primes.Shifted.InfiniteReciprocalTail

/-! # Literal real-scale sieve inputs and convergent reciprocal tails -/

noncomputable section
open LambertDigits.Primes.Shifted
namespace LambertDigits

/-- `lem:ew`: the printed three-class implication with real
counting scales and a genuinely convergent infinite reciprocal tail.
-/
theorem erdos_wagstaff_multiples_rate_real {S : Set ℕ} {ε : ℝ}
    (hε : 0<ε) (hεU : ε≤1/2)
    (hcount : HasRealLogCountingBound S)
    (hrare : HasRealSummableRareSmallOmega S ε) :
    HasRealMultiplesRate S (ε^2/12) :=
  erdos_wagstaff_multiples_rate hε hεU hcount.to_nat hrare.to_finite

/-- `lem:shifted-omega`: the full prime-factor estimate on
real scales, and both literal inputs of the three-class theorem,
including convergence of every positive reciprocal tail.
-/
theorem shifted_prime_factor_bounds_real (s : ℤ) (hs : s≠0) :
    HasRealShiftedOmegaBound s ∧
      HasRealLogCountingBound (positiveShiftedPrimes s) ∧
      HasRealSummableRareSmallOmega (positiveShiftedPrimes s) (1/4) :=
  ⟨shifted_primes_omega_bound_real s hs,
    (shifted_primes_hasLogCountingBound s).to_real,
    (shifted_primes_rare_small s hs).to_real_summable (by norm_num)⟩

end LambertDigits
#print axioms LambertDigits.erdos_wagstaff_multiples_rate_real
#print axioms LambertDigits.shifted_prime_factor_bounds_real
