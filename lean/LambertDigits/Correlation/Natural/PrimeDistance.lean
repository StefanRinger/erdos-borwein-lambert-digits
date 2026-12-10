import LambertDigits.Correlation.Natural.PrimeDistanceAdapter
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf
import LambertDigits.Primes.SiegelWalfisz.Endpoints
import LambertDigits.Primes.ShortSums.Targets

/-! # The unconditional prime-distance input for the correlation theorem

The infimum and pointwise formulations are equivalent. The unconditional
direction uses exactly the three already established prime blocks.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- Target (a): the input for the parallel Correlation branch, without an assumption.
-/
theorem prime_distance_input : LambertDigits.Correlation.Interface.PrimeDistanceInput :=
  prime_distance_input_from_factor
    (LambertDigits.Correlation.Logarithmic.prime_distance_factor_of_blocks
      LambertDigits.Primes.SiegelWalfisz.prime_block_small_height
      LambertDigits.Primes.ShortSums.prime_block_large_height
      LambertDigits.Primes.SiegelWalfisz.prime_block_mean_height)

#check @prime_distance_input_iff_factor
#check @prime_distance_input
#print axioms prime_distance_input_from_factor
#print axioms prime_distance_factor_from_input
#print axioms prime_distance_input_iff_factor
#print axioms prime_distance_input

end LambertDigits.Correlation.Natural
