import LambertDigits.Primes.ShortSums.HurwitzGrowth
import LambertDigits.Primes.ShortSums.LResidueClasses

/-! # The fully established connection from short sums to L-growth

The only open analytic input remains the explicitly quantified contract
`logarithmicSums`. Hurwitz continuation, truncation, weighting,
dyadic decomposition, and residue-class decomposition are established.
-/

noncomputable section

namespace LambertDigits.Primes.ShortSums

theorem sums_to_l_growth : sumsToLGrowth :=
  fun hS => l_function_growth_of_hurwitz (hurwitz_growth hS)

#print axioms sums_to_l_growth

end LambertDigits.Primes.ShortSums
