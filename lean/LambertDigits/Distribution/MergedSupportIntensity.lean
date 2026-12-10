import LambertDigits.Foundations.Analytic.MergedCanonicalMean

namespace LambertDigits.Distribution

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual canonical
merged support field, with original initial averaging and good classes,
has full intensity limit delta on every real cofinal source.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMergedMeanTendsto`.
-/
alias mergedSupportIntensity := LambertDigits.Foundations.Analytic.canonicalMergedMeanTendsto

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual canonical
merged field has intensity one when the original coefficients never vanish.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMergedMeanFullSupport`.
-/
alias mergedFullSupportIntensity := LambertDigits.Foundations.Analytic.canonicalMergedMeanFullSupport

#print axioms mergedSupportIntensity
#print axioms mergedFullSupportIntensity
end LambertDigits.Distribution
