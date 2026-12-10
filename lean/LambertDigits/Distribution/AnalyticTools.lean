import LambertDigits.Foundations.Analytic.GeometricTailsRealScale
import LambertDigits.Foundations.Analytic.PeriodicTransfer

namespace LambertDigits.Distribution

/-- Paper: transfer:geometric-tails (Lemma A.8), the full free geometric tail bounds
at every real scale and for arbitrary bounded integer laws, with no independence assumption.
-/
alias geometricTails := LambertDigits.Foundations.Analytic.geometricTailsRealScale

/-- Paper: transfer:periodic-approximation (Lemma A.10), the complete free periodic transfer.
-/
alias fractionalPeriodicApproximation := LambertDigits.Foundations.Analytic.fractionalPeriodicApproximation

/-- Paper: transfer:periodic-approximation (Lemma A.10), the complete free periodic transfer.
-/
alias periodicTransfer := LambertDigits.Foundations.Analytic.periodicTransfer

/-- Paper: transfer:periodic-approximation (Lemma A.10), the complete free periodic transfer.
-/
alias periodicTransferRealPrefixes := LambertDigits.Foundations.Analytic.periodicTransferRealPrefixes

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.geometricTails
#print axioms LambertDigits.Distribution.fractionalPeriodicApproximation
#print axioms LambertDigits.Distribution.periodicTransfer
#print axioms LambertDigits.Distribution.periodicTransferRealPrefixes
