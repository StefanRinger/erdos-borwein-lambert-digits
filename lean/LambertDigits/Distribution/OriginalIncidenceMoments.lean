import LambertDigits.Foundations.Analytic.OriginalClassIncidenceMoments
import LambertDigits.Foundations.Analytic.OriginalJointIncidenceMoments
import LambertDigits.Foundations.Analytic.UnmarkedIncidenceMoments

namespace LambertDigits.Distribution

/-- Paper: eq:arith-target-squares (Equation B.41), one original mark class,
with the actual phase density and the literal incidence normalization.
Source declaration: `LambertDigits.Foundations.Analytic.originalClassTargetSquareIncidenceMoment`.
-/
alias originalClassTargetSquareIncidenceMoment := LambertDigits.Foundations.Analytic.originalClassTargetSquareIncidenceMoment

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first
weighted moment of one original mark class has the same incidence limit.
Source declaration: `LambertDigits.Foundations.Analytic.originalClassTargetFirstIncidenceMoment`.
-/
alias originalClassTargetFirstIncidenceMoment := LambertDigits.Foundations.Analytic.originalClassTargetFirstIncidenceMoment

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first-minus-square
moment of one predetermined original mark class is negligible after division by I.
Source declaration: `LambertDigits.Foundations.Analytic.originalClassTargetMomentDifferenceTendstoZero`.
-/
alias originalClassTargetMomentDifferenceTendstoZero := LambertDigits.Foundations.Analytic.originalClassTargetMomentDifferenceTendstoZero

/-- Paper: eq:arith-weighted-first (Equation B.44), the literal o_R(I)
error for a predetermined original mark class on the unchanged real filter.
Source declaration: `LambertDigits.Foundations.Analytic.originalClassTargetMomentDifferenceLittleO`.
-/
alias originalClassTargetMomentDifferenceLittleO := LambertDigits.Foundations.Analytic.originalClassTargetMomentDifferenceLittleO

/-- Paper: eq:arith-target-squares (Equation B.41), the original targets of all
mark classes on the same field, divided by I, have the summed collision mass.
Source declaration: `LambertDigits.Foundations.Analytic.originalJointTargetSquareIncidenceMoment`.
-/
alias originalJointTargetSquareIncidenceMoment := LambertDigits.Foundations.Analytic.originalJointTargetSquareIncidenceMoment

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first weighted
moment of all original mark classes has the same incidence limit.
Source declaration: `LambertDigits.Foundations.Analytic.originalJointTargetFirstIncidenceMoment`.
-/
alias originalJointTargetFirstIncidenceMoment := LambertDigits.Foundations.Analytic.originalJointTargetFirstIncidenceMoment

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual common-field
first-minus-square moment divided by the original I tends to zero.
Source declaration: `LambertDigits.Foundations.Analytic.originalJointTargetMomentDifferenceTendstoZero`.
-/
alias originalJointTargetMomentDifferenceTendstoZero := LambertDigits.Foundations.Analytic.originalJointTargetMomentDifferenceTendstoZero

/-- Paper: eq:arith-weighted-first (Equation B.44), the literal o_R(I)
error for the complete original marked family, under the same coupling.
Source declaration: `LambertDigits.Foundations.Analytic.originalJointTargetMomentDifferenceLittleO`.
-/
alias originalJointTargetMomentDifferenceLittleO := LambertDigits.Foundations.Analytic.originalJointTargetMomentDifferenceLittleO

/-- Paper: eq:arith-target-squares (Equation B.41), every original unmarked
unit-target field has normalized target square sum tending to one.
Source declaration: `LambertDigits.Foundations.Analytic.unmarkedTargetSquareIncidenceMoment`.
-/
alias unmarkedTargetSquareIncidenceMoment := LambertDigits.Foundations.Analytic.unmarkedTargetSquareIncidenceMoment

/-- Paper: eq:arith-weighted-first (Equation B.44), the true tame additive
plus-array with unit targets has an o(I) first-minus-square error.
Source declaration: `LambertDigits.Foundations.Analytic.tameTargetMomentDifferenceLittleO`.
-/
alias tameTargetMomentDifferenceLittleO := LambertDigits.Foundations.Analytic.tameTargetMomentDifferenceLittleO

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual n+omega(n)
array has the literal o(I) unit-target error on every real cofinal filter.
Source declaration: `LambertDigits.Foundations.Analytic.plusOmegaTargetMomentDifferenceLittleO`.
-/
alias plusOmegaTargetMomentDifferenceLittleO := LambertDigits.Foundations.Analytic.plusOmegaTargetMomentDifferenceLittleO

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual n-omega(n)
array has the literal o(I) unit-target error on every real cofinal filter.
Source declaration: `LambertDigits.Foundations.Analytic.minusOmegaTargetMomentDifferenceLittleO`.
-/
alias minusOmegaTargetMomentDifferenceLittleO := LambertDigits.Foundations.Analytic.minusOmegaTargetMomentDifferenceLittleO

end LambertDigits.Distribution
