import LambertDigits.Primes.ShortSums.ClassicalConditioning
import LambertDigits.Primes.ShortSums.KorobovPolynomialSums
import LambertDigits.Primes.ShortSums.ShortSumsClosure
import LambertDigits.Primes.ShortSums.TaylorClosure
import LambertDigits.Primes.ShortSums.SumsToGrowth

/-!
# A closed route from the classical mean value theorem to L-growth

Every analytic proposition used here has a proof in this library.
No literature assumption is a theorem parameter.
-/

noncomputable section

namespace LambertDigits.Primes.ShortSums

/-- Korobov, the uniform parameter calculation, and the Taylor
adapter close the passage from the classical mean value theorem to logarithmic sums. -/
theorem mean_to_sums : meanToSums := by
  intro hM
  exact logarithmic_sums_of_normalized_taylor_double_sums
    (normalized_taylor_double_sums_of_korobov hM korobov_polynomial_sums)

/-- Unconditional logarithmic exponential-sum bound. -/
theorem logarithmic_sums : logarithmicSums :=
  mean_to_sums vinogradov_mean

/-- Unconditional L-growth with explicitly controlled modulus dependence. -/
theorem l_function_growth : lFunctionGrowth :=
  sums_to_l_growth logarithmic_sums

#print axioms mean_to_sums
#print axioms logarithmic_sums
#print axioms l_function_growth

end LambertDigits.Primes.ShortSums
