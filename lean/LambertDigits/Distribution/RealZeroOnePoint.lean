import LambertDigits.Foundations.Analytic.RealZeroUnweightedOnePoint
import LambertDigits.Foundations.Analytic.LiteralHeightIdentification

noncomputable section
namespace LambertDigits.Distribution

/-- Paper: zero:onepoint, both weighted one-point bounds over every sufficiently large real N.
Source declaration: `LambertDigits.Foundations.Analytic.realZeroWeightedOnePoint`.
-/
alias realZeroWeightedOnePoint := LambertDigits.Foundations.Analytic.realZeroWeightedOnePoint

/-- Paper: zero:onepoint, both unweighted bounds with the printed factors omitted.
Source declaration: `LambertDigits.Foundations.Analytic.realZeroUnweightedOnePoint`.
-/
alias realZeroUnweightedOnePoint := LambertDigits.Foundations.Analytic.realZeroUnweightedOnePoint

/-- Paper: zero:onepoint, exact identification with both printed infinite divisor-indicator sums.
Source declaration: `LambertDigits.Foundations.Analytic.literalZeroHeightEqPrinted`.
-/
alias realZeroHeightEqPrinted := LambertDigits.Foundations.Analytic.literalZeroHeightEqPrinted

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.realZeroWeightedOnePoint
#print axioms LambertDigits.Distribution.realZeroUnweightedOnePoint

#print axioms LambertDigits.Distribution.realZeroHeightEqPrinted
