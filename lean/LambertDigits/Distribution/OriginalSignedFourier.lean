import LambertDigits.Foundations.Analytic.OriginalSignedFourierLiteral

/-! the full displayed original signed Fourier identity of C.5.
-/

namespace LambertDigits.Distribution

/-- Paper: eq:res-pair-fourier (Equation C.5), the literal two-sided display,
with the factor two and both original marks on every real inner scale.
Source declaration: `LambertDigits.Foundations.Analytic.originalSignedFourierLiteralUniform`.
-/
alias originalSignedFourier := LambertDigits.Foundations.Analytic.originalSignedFourierLiteralUniform

/-- Paper: eq:res-pair-fourier (Equation C.5), the explicit original far-pair
and source-boundary error before taking its uniform limit.
Source declaration: `LambertDigits.Foundations.Analytic.originalSignedFourierBoundaryBound`.
-/
alias originalSignedFourierBoundary := LambertDigits.Foundations.Analytic.originalSignedFourierBoundaryBound

/-- Paper: eq:res-pair-fourier (Equation C.5), all displayed shifted original
sources are positive uniformly at every real allowed inner scale.
Source declaration: `LambertDigits.Foundations.Analytic.originalSignedSourcesPositiveUniform`.
-/
alias originalSignedSourcesPositive := LambertDigits.Foundations.Analytic.originalSignedSourcesPositiveUniform

#print axioms originalSignedFourier
#print axioms originalSignedFourierBoundary
#print axioms originalSignedSourcesPositive

end LambertDigits.Distribution
