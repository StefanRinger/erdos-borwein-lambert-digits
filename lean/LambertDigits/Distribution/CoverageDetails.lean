import LambertDigits.Foundations.Analytic.TailCoefficientBounds
import LambertDigits.Foundations.Analytic.OriginalSeriesNormalForm
import LambertDigits.Foundations.Analytic.OriginalWeightedTailBound
import LambertDigits.Foundations.Analytic.PureCircleFourier
import LambertDigits.Foundations.Analytic.RealSourceAtomAsymptotic
import LambertDigits.Foundations.Analytic.LogarithmicCircleOrbit
import LambertDigits.Foundations.Analytic.RealNaturalMeans
import LambertDigits.Foundations.Analytic.PrimePatternTotalVariation
import LambertDigits.Foundations.Analytic.CountingCounterexamples

namespace LambertDigits.Distribution

/-- Paper: tail:eta, the specified fractional moment,
with the original exceptional growth constant retained.
Source declaration: `LambertDigits.Foundations.Analytic.activeCoefficientTailBound`.
-/
alias activeCoefficientTailBound := LambertDigits.Foundations.Analytic.activeCoefficientTailBound

/-- Paper: tail:eta, both literal bounds for the whole
multiplicative class, at every positive integer.
Source declaration: `LambertDigits.Foundations.Analytic.activeCoefficientTailBounds`.
-/
alias activeCoefficientTailBounds := LambertDigits.Foundations.Analytic.activeCoefficientTailBounds

/-- Paper: tail:eta, both literal bounds for every
additive-class coefficient, with eta_0 exactly one.
Source declaration: `LambertDigits.Foundations.Analytic.additiveCoefficientTailBounds`.
-/
alias additiveCoefficientTailBounds := LambertDigits.Foundations.Analytic.additiveCoefficientTailBounds

/-- Paper: eq:res-normalform (Equation 3.2), the literal term identity
with the original exponent, integer height and subcell.
Source declaration: `LambertDigits.Foundations.Analytic.originalCoefficientNormalForm`.
-/
alias originalCoefficientNormalForm := LambertDigits.Foundations.Analytic.originalCoefficientNormalForm

/-- Paper: eq:res-normalform (Equation 3.2), the original series
as the sum of its exact source weights at their actual heights.
Source declaration: `LambertDigits.Foundations.Analytic.originalSeriesNormalForm`.
-/
alias originalSeriesNormalForm := LambertDigits.Foundations.Analytic.originalSeriesNormalForm

/-- Paper: eq:res-normalform (Equation 3.2), the literal support
restriction U(n)≠0 in the unrounded original source sum.
Source declaration: `LambertDigits.Foundations.Analytic.originalSupportedSeriesNormalForm`.
-/
alias originalSupportedSeriesNormalForm := LambertDigits.Foundations.Analytic.originalSupportedSeriesNormalForm

/-- Paper: eq:res-normalform (Equation 3.2), absolute convergence
of the actual untruncated source normal form.
Source declaration: `LambertDigits.Foundations.Analytic.originalSeriesNormalFormAbsolutelySummable`.
-/
alias originalSeriesNormalFormAbsolutelySummable := LambertDigits.Foundations.Analytic.originalSeriesNormalFormAbsolutelySummable

/-- Paper: eq:res-weighted-tail (Equation 3.13), both literal averaged
original-mark tail bounds, with the original integer heights, all real
scales Y≥1, and B=c^r. The condition 0<n records the paper's positive
source indices; no source, window, height or midpoint is rounded.
Source declaration: `LambertDigits.Foundations.Analytic.originalWeightedTailBound`.
-/
alias originalWeightedTailBound := LambertDigits.Foundations.Analytic.originalWeightedTailBound

/-- Paper: eq:res-fourier (Equation 3.14), the original positive
pure-column model has a summable actual circle budget.
Source declaration: `LambertDigits.Foundations.Analytic.purePositiveCircleBudget`.
-/
alias purePositiveCircleBudget := LambertDigits.Foundations.Analytic.purePositiveCircleBudget

/-- Paper: eq:res-fourier (Equation 3.14), the exact positive-column
Fourier formula of the original pure circle law, for every integer k.
Source declaration: `LambertDigits.Foundations.Analytic.pureCircleFourierFormula`.
-/
alias pureCircleFourierFormula := LambertDigits.Foundations.Analytic.pureCircleFourierFormula

/-- Paper: eq:arith-atom (Equation B.28), the two-sided relative error
of every actual atom on the original real source.
Source declaration: `LambertDigits.Foundations.Analytic.realSourceAtomRelativeError`.
-/
alias realSourceAtomRelativeError := LambertDigits.Foundations.Analytic.realSourceAtomRelativeError

/-- Paper: eq:arith-atom (Equation B.28), the literal two-sided
`(1 + error) / N` atom formula, with an explicit absolute error.
Source declaration: `LambertDigits.Foundations.Analytic.realSourceAtomFormula`.
-/
alias realSourceAtomFormula := LambertDigits.Foundations.Analytic.realSourceAtomFormula

/-- Paper: eq:arith-atom (Equation B.28), the accompanying literal
ceiling-fiber bound on the same real source.
Source declaration: `LambertDigits.Foundations.Analytic.realSourceCeilingAtomBound`.
-/
alias realSourceCeilingAtomBound := LambertDigits.Foundations.Analytic.realSourceCeilingAtomBound

/-- Paper: eq:res-circle-orbit-sum (Equation B.51), the bilateral
orbit is summable under the literal finite denominator hypothesis.
Source declaration: `LambertDigits.Foundations.Analytic.circleOrbitLogSummable`.
-/
alias circleOrbitLogSummable := LambertDigits.Foundations.Analytic.circleOrbitLogSummable

/-- Paper: eq:res-circle-orbit-sum (Equation B.51), the literal
positive-logarithm bound, with C_B = 2 + 1/log B and no exclusion of w = 0.
Source declaration: `LambertDigits.Foundations.Analytic.circleOrbitLogBound`.
-/
alias circleOrbitLogBound := LambertDigits.Foundations.Analytic.circleOrbitLogBound

/-- Paper: cor:inc-logfrequency (Corollary B.7), the actual prefix
mean of every bounded real sequence follows from its means on all real
dyadic intervals. Both cutoffs are literal real cutoffs.
Source declaration: `LambertDigits.Foundations.Analytic.realNaturalMeanOfDyadic`.
-/
alias realNaturalMeanOfDyadic := LambertDigits.Foundations.Analytic.realNaturalMeanOfDyadic

/-- Paper: cor:inc-logfrequency (Corollary B.7), a fixed residue-class
indicator and any fixed normalization are included without a new
probability assumption. The predicate may in particular be a fixed
congruence class.
Source declaration: `LambertDigits.Foundations.Analytic.realNaturalMaskedMeanOfDyadic`.
-/
alias realNaturalMaskedMeanOfDyadic := LambertDigits.Foundations.Analytic.realNaturalMaskedMeanOfDyadic

/-- Paper: poly:countTV, the full prime-pattern law before any
Poisson replacement, with exactly the two stated error terms.
Source declaration: `LambertDigits.Foundations.Analytic.primePatternTotalVariationBound`.
-/
alias primePatternTotalVariationBound := LambertDigits.Foundations.Analytic.primePatternTotalVariationBound

/-- Paper: poly:countTV, common real thresholds precede the
modulus, every finite offset set, every prime subset and every initial class.
Source declaration: `LambertDigits.Foundations.Analytic.primePatternTotalVariationUniform`.
-/
alias primePatternTotalVariationUniform := LambertDigits.Foundations.Analytic.primePatternTotalVariationUniform

/-- Paper: rem:inc-affine (Remark B.5), the actual affine source satisfies
all finite incidence, entropy, intensity and pair formulas, while its
conditional square sum has the stated exact size.
Source declaration: `LambertDigits.Foundations.Analytic.affineCounterexampleFinite`.
-/
alias affineCounterexampleFinite := LambertDigits.Foundations.Analytic.affineCounterexampleFinite

/-- Paper: rem:inc-affine (Remark B.5), exactly one dense row and one hit
in every other row, for every actual pair of affine coefficients.
Source declaration: `LambertDigits.Foundations.Analytic.affineCounterexamplePath`.
-/
alias affineCounterexamplePath := LambertDigits.Foundations.Analytic.affineCounterexamplePath

/-- Paper: rem:inc-affine (Remark B.5), the complete distribution of a
fixed cell, against every real test, with no asymptotic approximation.
Source declaration: `LambertDigits.Foundations.Analytic.affineCounterexampleCellLaw`.
-/
alias affineCounterexampleCellLaw := LambertDigits.Foundations.Analytic.affineCounterexampleCellLaw

/-- Paper: rem:inc-affine (Remark B.5), the entropy budget is small,
the separate square condition fails, and every predetermined cell
converges to one hit despite the Poisson pair upper bound.
Source declaration: `LambertDigits.Foundations.Analytic.affineCounterexampleLimits`.
-/
alias affineCounterexampleLimits := LambertDigits.Foundations.Analytic.affineCounterexampleLimits

/-- Paper: rem:inc-thin-windows (Remark B.6), the actual uniform
permutation source has the literal log-factorial entropy, its finite
bound, the exact square sum and pair count, and every cell has mean one.
Source declaration: `LambertDigits.Foundations.Analytic.thinWindowCounterexampleFinite`.
-/
alias thinWindowCounterexampleFinite := LambertDigits.Foundations.Analytic.thinWindowCounterexampleFinite

/-- Paper: rem:inc-thin-windows (Remark B.6), the predetermined zero
row contains q cells, each certainly hit exactly once, and its actual
absolute characteristic-function error equals 1+exp(-2).
Source declaration: `LambertDigits.Foundations.Analytic.thinWindowCounterexampleRow`.
-/
alias thinWindowCounterexampleRow := LambertDigits.Foundations.Analytic.thinWindowCounterexampleRow

/-- Paper: rem:inc-thin-windows (Remark B.6), both actual small budgets
hold and the pair target is correct, but the predetermined row has
vanishing density and its Fourier error does not tend to zero.
Source declaration: `LambertDigits.Foundations.Analytic.thinWindowCounterexampleLimits`.
-/
alias thinWindowCounterexampleLimits := LambertDigits.Foundations.Analytic.thinWindowCounterexampleLimits

end LambertDigits.Distribution
