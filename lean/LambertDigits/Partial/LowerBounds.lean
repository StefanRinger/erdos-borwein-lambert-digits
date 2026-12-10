import LambertDigits.Pairs.Arithmetic.Endpoints
import LambertDigits.NumberFields.Galois.UnitSums

/-! The correlation-free and explicitly conditional clauses of Theorem.
All coefficients, integer heights, finite scale sets and marked counts are
those of the original partially active data.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(i)), all three clauses of
Proposition, retaining precisely its stated upper-pair premises.
-/
alias partialArithmeticCountingInterface := LambertDigits.Pairs.Arithmetic.arithmeticCountingInterface

/-- Paper: thm:res-partial (Theorem 3.19(i)), the exact correlation-free
collision and empty-height bounds, including half activity.
-/
alias partialArithmeticLowerBounds := LambertDigits.Pairs.Arithmetic.arithmeticCountingLowerBounds

/-- Paper: thm:res-partial (Theorem 3.19(i)), the actual all-scale
dyadic lower density of merged empty heights is at least exp(-δ).
-/
alias partialVoidDyadicLiminf := LambertDigits.Pairs.Arithmetic.arithmeticVoidDyadicLiminf

/-- Paper: thm:res-partial (Theorem 3.19(i)), the actual natural lower
density of merged empty heights is at least exp(-δ).
-/
alias partialVoidNaturalLiminf := LambertDigits.Pairs.Arithmetic.arithmeticVoidNaturalLiminf

/-- Paper: thm:res-partial (Theorem 3.19(i)), Corollary with its
literal original marked positive-excess hypothesis.
-/
alias partialConditionalNaturalFrequencies := LambertDigits.Pairs.Arithmetic.naturalCollisionFrequencies

/-- Paper: thm:res-partial (Theorem 3.19(i)), Corollary in its
equivalent aggregate cumulative upper-bound form.
-/
alias partialConditionalNaturalFrequenciesFromUpper :=
  LambertDigits.Pairs.Arithmetic.naturalCollisionFrequenciesFromUpper

/-- Paper: lem:res-local-densities (Lemma 3.2), as extended by
thm:res-partial (Theorem 3.19(i)), the uniform first-moment prefix bound
for the actual integer marks.
-/
alias partialUnitMarkLinearPrefix := LambertDigits.NumberFields.Galois.PartiallyActiveData.exists_unitMark_linear_prefix

end LambertDigits.Partial
