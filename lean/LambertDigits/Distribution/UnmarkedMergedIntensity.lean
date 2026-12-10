import LambertDigits.Foundations.Analytic.CanonicalUnmarkedMean

namespace LambertDigits.Distribution

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
plus-omega field has intensity one for every fixed retained fraction.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalPlusOmegaMeanTendsto`.
-/
alias plusOmegaMergedIntensity := LambertDigits.Foundations.Analytic.canonicalPlusOmegaMeanTendsto

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
minus-omega field has intensity one for every fixed retained fraction.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMinusOmegaMeanTendsto`.
-/
alias minusOmegaMergedIntensity := LambertDigits.Foundations.Analytic.canonicalMinusOmegaMeanTendsto

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
tame additive plus field has intensity one on every real cofinal source.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalTamePlusMeanTendsto`.
-/
alias tamePlusMergedIntensity := LambertDigits.Foundations.Analytic.canonicalTamePlusMeanTendsto

#print axioms plusOmegaMergedIntensity
#print axioms minusOmegaMergedIntensity
#print axioms tamePlusMergedIntensity
end LambertDigits.Distribution
