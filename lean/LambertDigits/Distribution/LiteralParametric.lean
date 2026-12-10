import LambertDigits.Foundations.Analytic.LiteralParametricThreshold
import LambertDigits.Foundations.Analytic.LiteralParametricThresholdLocal

namespace LambertDigits.Distribution

/-- Paper: as:parametric and eq:as-parametric (Proposition E.3 and
equation (the corresponding statement)), both original bounds at real x, the exact exponent
1/(1200W), supply-local power rules and the one canonical eta.
Source declaration: `LambertDigits.Foundations.Analytic.literalParametricThreshold`.
-/
alias parametricCorrelation := LambertDigits.Foundations.Analytic.literalParametricThreshold

/-- Paper: as:parametric and eq:as-parametric (Proposition E.3 and
equation (the corresponding statement)), the additional literal sufficiency of SI only on the
nonempty pieces consumed by centering. All absolute constants and the
threshold precede both functions and every moving arithmetic parameter.
Source declaration: `LambertDigits.Foundations.Analytic.literalParametricThresholdLocal`.
-/
alias parametricCorrelationOnPieces := LambertDigits.Foundations.Analytic.literalParametricThresholdLocal

/-- Paper: as:parametric, the explicit zero-function
case of the original complex progression correlation.
Source declaration: `LambertDigits.Foundations.Analytic.literalCorrelationZero`.
-/
alias parametricCorrelationZero := LambertDigits.Foundations.Analytic.literalCorrelationZero

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.parametricCorrelation
#print axioms LambertDigits.Distribution.parametricCorrelationOnPieces
#print axioms LambertDigits.Distribution.parametricCorrelationZero
