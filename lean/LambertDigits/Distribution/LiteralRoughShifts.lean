import LambertDigits.Foundations.Analytic.LiteralRoughShiftPaper

namespace LambertDigits.Distribution

/-- Paper: as:rough, the full displayed weighted rough-shift
estimate on the original real source, under L^A_0 <= log x and with the
literal closed roughness cutoff and the original progression restriction.
Source declaration: `LambertDigits.Foundations.Analytic.literalWeightedRoughShiftsLogScale`.
-/
alias weightedRoughShifts := LambertDigits.Foundations.Analytic.literalWeightedRoughShiftsLogScale

/-- Paper: as:rough, the same literal estimate with the
exponential form of the positive source lower bound.
Source declaration: `LambertDigits.Foundations.Analytic.literalWeightedRoughShiftsPaperScale`.
-/
alias weightedRoughShiftsExponentialScale := LambertDigits.Foundations.Analytic.literalWeightedRoughShiftsPaperScale

#print axioms weightedRoughShifts
#print axioms weightedRoughShiftsExponentialScale
end LambertDigits.Distribution
