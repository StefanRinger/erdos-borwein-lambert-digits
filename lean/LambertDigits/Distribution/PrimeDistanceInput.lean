import LambertDigits.Correlation.Natural.PrimeDistanceAdapter
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf
import LambertDigits.Primes.SiegelWalfisz.Blocks
import LambertDigits.Primes.SiegelWalfisz.Assembly
import LambertDigits.Primes.ShortSums.Targets

/-! Closed prime-distance input from the proved prime-block components. -/

namespace LambertDigits.Correlation.Natural

/-- Target (a): the input for the parallel Correlation branch, without an assumption.
-/
theorem prime_distance_input : LambertDigits.Correlation.Interface.PrimeDistanceInput :=
  prime_distance_input_from_factor
    (LambertDigits.Correlation.Logarithmic.prime_distance_factor_of_blocks
      (LambertDigits.Primes.SiegelWalfisz.prime_block_small_height_from_quotient
        LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
        LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound)
      LambertDigits.Primes.ShortSums.prime_block_large_height
      (LambertDigits.Primes.SiegelWalfisz.prime_block_mean_height_from_zeta
        LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
        LambertDigits.Primes.SiegelWalfisz.zeta_far_quotient_bound
        LambertDigits.Primes.SiegelWalfisz.zeta_pole_remainder_bound))

end LambertDigits.Correlation.Natural
