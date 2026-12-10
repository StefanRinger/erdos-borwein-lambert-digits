import LambertDigits.Foundations.Analytic.MergedAntipinningConvergence
import LambertDigits.Foundations.Analytic.MergedPoissonMaximumLogarithm

namespace LambertDigits.Distribution

/-- Paper: eq:arith-merged-antipin (Equation B.48), the original canonical
merged field satisfies the displayed finite bound with h_*=ceil(r/t),
the actual maximum Poisson atom, and the original incidence denominator.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMergedAntipinningEventually`.
-/
alias mergedAntipinning := LambertDigits.Foundations.Analytic.canonicalMergedAntipinningEventually

/-- Paper: eq:arith-merged-antipin (Equation B.48), the literal displayed
maximum-atom right side tends to zero on every real cofinal source.
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMergedMaximumMajorantTendsto`.
-/
alias mergedAntipinningRemainder := LambertDigits.Foundations.Analytic.canonicalMergedMaximumMajorantTendsto

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual conditional
square sum of the original canonical merged field divided by I is o(1).
Source declaration: `LambertDigits.Foundations.Analytic.canonicalMergedS2Tendsto`.
-/
alias mergedConditionalSquareSum := LambertDigits.Foundations.Analytic.canonicalMergedS2Tendsto

/-- Paper: eq:arith-merged-antipin (Equation B.48), the surrounding text
log(1/(h_* eta_0))=nu/2+O_g(1), with the true attained maximum.
Source declaration: `LambertDigits.Foundations.Analytic.mergedPoissonMaximumLogarithmIsBigO`.
-/
alias mergedPoissonLogarithm := LambertDigits.Foundations.Analytic.mergedPoissonMaximumLogarithmIsBigO

#print axioms mergedAntipinning
#print axioms mergedAntipinningRemainder
#print axioms mergedConditionalSquareSum
#print axioms mergedPoissonLogarithm
end LambertDigits.Distribution
