import LambertDigits.Foundations.Analytic.LiteralPaperRetainedMass

namespace LambertDigits.Distribution

/-- Paper: as:mass, the complete literal supply-and-mass
statement, with the original half-open columns and both bounds for S_0.
Source declaration: `LambertDigits.Foundations.Analytic.literalPaperSuppliesRetainedMass`.
-/
alias paperSuppliesRetainedMass := LambertDigits.Foundations.Analytic.literalPaperSuppliesRetainedMass

/-- Paper: as:mass, the same full retained-mass bounds
uniformly in every positive bin width.
Source declaration: `LambertDigits.Foundations.Analytic.eventuallyLiteralPaperRetainedMass`.
-/
alias paperSuppliesRetainedMassUniform := LambertDigits.Foundations.Analytic.eventuallyLiteralPaperRetainedMass

/-- Paper: as:mass, the exact finite numerical bin sum
used by centering equals the same retained mass S_0.
Source declaration: `LambertDigits.Foundations.Analytic.literalPaperNumericalBinMass`.
-/
alias paperSuppliesNumericalBinMass := LambertDigits.Foundations.Analytic.literalPaperNumericalBinMass

#print axioms paperSuppliesRetainedMass
#print axioms paperSuppliesRetainedMassUniform
#print axioms paperSuppliesNumericalBinMass
end LambertDigits.Distribution
