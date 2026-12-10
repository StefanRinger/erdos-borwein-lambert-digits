import LambertDigits.Partial.LocalDensities
import LambertDigits.Partial.LowerBounds

/-! # The correlation-free arithmetic clauses for actual partially active data -/
namespace LambertDigits.Distribution

/-- Paper: lem:res-local-densities (Lemma 3.2), extended by
thm:res-partial (Theorem 3.19(i)). No correlation input is required.
-/
alias partialLocalDensities := LambertDigits.Partial.partialLocalDensities

/-- Paper: thm:res-partial (Theorem 3.19(i)), retaining exactly the
conditional premises of Proposition.
-/
alias partialArithmeticCountingInterface :=
  LambertDigits.Partial.partialArithmeticCountingInterface

/-- Paper: thm:res-partial (Theorem 3.19(i)), the correlation-free
collision and empty-height bounds.
-/
alias partialArithmeticLowerBounds := LambertDigits.Partial.partialArithmeticLowerBounds

/-- Paper: thm:res-partial (Theorem 3.19(i)), the actual dyadic lower
density of merged empty heights.
-/
alias partialVoidDyadicLiminf := LambertDigits.Partial.partialVoidDyadicLiminf

/-- Paper: thm:res-partial (Theorem 3.19(i)), the actual natural lower
density of merged empty heights.
-/
alias partialVoidNaturalLiminf := LambertDigits.Partial.partialVoidNaturalLiminf

/-- Paper: thm:res-partial (Theorem 3.19(i)), Corollary under its
stated original positive-excess hypothesis.
-/
alias partialConditionalNaturalFrequencies :=
  LambertDigits.Partial.partialConditionalNaturalFrequencies

/-- Paper: thm:res-partial (Theorem 3.19(i)), Corollary under its
equivalent aggregate cumulative upper-bound hypothesis.
-/
alias partialConditionalNaturalFrequenciesFromUpper :=
  LambertDigits.Partial.partialConditionalNaturalFrequenciesFromUpper

end LambertDigits.Distribution
