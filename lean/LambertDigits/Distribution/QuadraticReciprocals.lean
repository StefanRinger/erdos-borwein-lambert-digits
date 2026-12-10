import LambertDigits.Applications.Extensions.GoldenReciprocals

namespace LambertDigits.Distribution

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16).
-/
alias quadraticReciprocalLaws := LambertDigits.Applications.Extensions.quadraticReciprocalLaws

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16), the literal pair
orbit for epsilon=+1 tends to zero in natural density.
-/
alias quadraticPositivePairDensity := LambertDigits.Applications.Extensions.quadraticPositivePairDensity

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16), one common set
of natural density one on which the full consecutive pair converges to zero.
-/
alias quadraticPositivePairDensityOne := LambertDigits.Applications.Extensions.quadraticPositivePairDensityOne

/-- Paper: cor:golden / cor:psi / cor:tauphi (Corollary 9.17).
-/
alias goldenReciprocalLaws := LambertDigits.Applications.Extensions.goldenReciprocalLaws

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.quadraticReciprocalLaws
#print axioms LambertDigits.Distribution.quadraticPositivePairDensity
#print axioms LambertDigits.Distribution.quadraticPositivePairDensityOne
#print axioms LambertDigits.Distribution.goldenReciprocalLaws
