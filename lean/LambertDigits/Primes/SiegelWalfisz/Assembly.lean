import LambertDigits.Primes.SiegelWalfisz.L1
import LambertDigits.Primes.SiegelWalfisz.Growth
import LambertDigits.Primes.SiegelWalfisz.ThreeFourOne
import LambertDigits.Primes.SiegelWalfisz.ZetaFar
import LambertDigits.Primes.SiegelWalfisz.ZetaPole
import LambertDigits.Primes.SiegelWalfisz.PrimeWeights
import LambertDigits.Primes.SiegelWalfisz.EulerIntegral
import LambertDigits.Primes.SiegelWalfisz.Transfer

/-! # Inserting the elementary analytic components

The following statements insert the established analytic components
and have no additional analytic parameters.
-/

namespace LambertDigits.Primes.SiegelWalfisz

theorem small_l_quotient_bound : smallLQuotientBound :=
  small_l_quotient_bound_from_l1_and_growth
    real_l1_lower_bound non_principal_character_growth

theorem powers_block_transfer_without_additional_assumption : powersBlockTransfer :=
  powers_block_transfer prime_powers_weight_error horizontal_euler_identity

#print axioms small_l_quotient_bound
#print axioms powers_block_transfer_without_additional_assumption

end LambertDigits.Primes.SiegelWalfisz
