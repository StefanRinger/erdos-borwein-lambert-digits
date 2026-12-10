import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.Primes.SiegelWalfisz.L1Kernel

/-! # Type matching for the public Lambert L1 kernel

The public kernel already exports the unconditional Lambert Abel bound
and real L1 lower bound. Only the unchanged named contract types are
checked here.
-/

namespace LambertDigits.Primes.SiegelWalfisz

example : lambertAbelBound := lambert_abel_bound

example : realL1LowerBound := real_l1_lower_bound

#print axioms lambert_abel_bound
#print axioms real_l1_lower_bound

end LambertDigits.Primes.SiegelWalfisz
