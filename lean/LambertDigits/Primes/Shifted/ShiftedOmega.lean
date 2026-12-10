import LambertDigits.Primes.Shifted.ShiftedOmegaScales
import LambertDigits.Primes.Shifted.ShiftedOmegaFinite

/-! # The uniform prime-factor estimate for every nonzero shift

The finite sieve estimate and the logarithmic cutoff argument are
combined here without an additional analytic premise.
-/

noncomputable section

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: shifted primes have the printed
uniform generating-function bound for their number of prime factors.
-/
theorem shifted_primes_omega_bound (s : ℤ) (hs : s ≠ 0) :
    HasShiftedOmegaBound s :=
  shiftedOmegaBound_of_finite_sieve s smoothRankinExponent_pos.le
    (shiftedOmega_finite_bound s hs)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.shifted_primes_omega_bound
