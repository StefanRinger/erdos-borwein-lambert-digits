import LambertDigits.Applications.Extensions.ThinSeries
import LambertDigits.Applications.Extensions.ThinProofChain

/-! . Closed consumers of the unchanged original proof chain.
The literal extreme-digit-block consequence is assembled separately.
-/

namespace LambertDigits.Distribution

/-- Paper: prop:badic (Proposition 9.5(i)).
-/
alias thinSeriesApproximation := LambertDigits.Applications.Extensions.thinSeriesApproximation

/-- Paper: prop:badic (Proposition 9.5(i)).
-/
alias thinSeriesNotBadicRational := LambertDigits.Applications.Extensions.thinSeriesNotBadicRational

/-- Paper: prop:badic (Proposition 9.5(i)).
-/
alias thinSeriesRationalDenominator := LambertDigits.Applications.Extensions.thinSeriesRationalDenominator

/-- Paper: prop:badic (Proposition 9.5(ii)).
-/
alias thinSeriesIrrational := LambertDigits.Applications.Extensions.thinSeriesIrrational

/-- Paper: prop:badic (paragraph after Proposition).
-/
alias thinSeriesApproximationExponent := LambertDigits.Applications.Extensions.thinSeriesApproximationExponent

/-- Paper: prop:badic (paragraph after Proposition).
-/
alias thinDivisorCoefficients := LambertDigits.Applications.Extensions.thinDivisorCoefficients

/-- Paper: prop:badic (paragraph after Proposition).
-/
alias thinPerturbationRationalIffFinite := LambertDigits.Applications.Extensions.thinPerturbationRationalIffFinite

/-- Paper: prop:badic (paragraph after Proposition).
-/
alias thinPerturbationRationalIffFiniteCanonical :=
  LambertDigits.Applications.Extensions.thinPerturbationRationalIffFiniteCanonical

/-- Paper: prop:badic (paragraph after Proposition).
-/
alias thinPerturbationIrrationalIffInfinite :=
  LambertDigits.Applications.Extensions.thinPerturbationIrrationalIffInfinite

/-- Paper: lem:thin-compare.
-/
alias thinSeriesComparison := LambertDigits.Applications.Extensions.thinSeriesComparison

/-- Paper: lem:thin-slice.
-/
alias thinSeriesSlices := LambertDigits.Applications.Extensions.thinSeriesSlices

/-- Paper: cor:thin-primepowers.
-/
alias thinSeriesPrimePowers := LambertDigits.Applications.Extensions.thinSeriesPrimePowers

/-- Paper: eq:thin-count.
-/
alias thinSeriesSparseSupport := LambertDigits.Applications.Extensions.thinSeriesSparseSupport

/-- Paper: lem:thin-sparse.
-/
alias thinSeriesSparseIrrational := LambertDigits.Applications.Extensions.thinSeriesSparseIrrational

end LambertDigits.Distribution
