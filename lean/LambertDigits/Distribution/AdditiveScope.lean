import LambertDigits.Applications.Extensions.NegativeAdditiveScope
import LambertDigits.Applications.Extensions.CrtScopeLogDensity

namespace LambertDigits.Distribution

/-- Paper: rem:additive-shift-scope (Remark 4.3), the complete negative
additive counterexample, including every positive original height and
unbounded negative values.
-/
alias negativeAdditiveScope := LambertDigits.Applications.Extensions.negativeAdditiveScopeCounterexample

/-- Paper: rem:additive-shift-scope (Remark 4.3), the literal nonnegative
CRT counterexample with prime value 44100, actual empty fibers, natural
periodic density 457/1225 and failure of the logarithmic Poisson(1) zero law.
-/
alias nonnegativeAdditiveScope := LambertDigits.Applications.Extensions.nonnegativeAdditiveScopeCounterexample

/-- Paper: rem:additive-shift-scope (Remark 4.3), the lower natural
frequency of zero multiplicity for the actual original CRT shift.
-/
alias additiveScopeNaturalZeroLower := LambertDigits.Applications.Extensions.crtScopeZeroNaturalLower

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.negativeAdditiveScope
#print axioms LambertDigits.Distribution.nonnegativeAdditiveScope
#print axioms LambertDigits.Distribution.additiveScopeNaturalZeroLower
