
import LambertDigits.Applications.Extensions.CharacterScopeClosed

namespace LambertDigits.Distribution

/-- Paper: rem:res-partial-scope (Remark G.5), the exact half-active
prime set and density of the original character counterexample.
-/
alias characterScopeActivity := LambertDigits.Applications.Extensions.modFourCharacterActivity

/-- Paper: rem:res-partial-scope (Remark G.5), the literal coefficients
4^Omega, exponent 2*Omega, unit one, support density one and Gamma=1/2.
-/
alias characterScopeOriginalParameters := LambertDigits.Applications.Extensions.modFourCharacterOriginalParameters

/-- Paper: rem:res-partial-scope (Remark G.5), the missing residue three
for every original integer height, with no truncation of subtraction.
-/
alias characterScopeMissingHeightClass := LambertDigits.Applications.Extensions.modFourCharacterMissingHeightClass

/-- Paper: rem:res-partial-scope (Remark G.5), exact independence of
window depth for the original excess, including its positive parts.
-/
alias characterScopeExcessIndependent := LambertDigits.Applications.Extensions.modFourCharacterExcessIndependent

/-- Paper: rem:res-partial-scope (Remark G.5), strictly positive liminf
of the genuine original Ex_1 across all real scales. The mod-four
Mertens input is discharged by the Gaussian prime-ideal proof.
-/
alias characterScopeExcessLiminfPositive := LambertDigits.Applications.Extensions.modFourCharacterExcessLiminfPositive

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.characterScopeActivity
#print axioms LambertDigits.Distribution.characterScopeOriginalParameters
#print axioms LambertDigits.Distribution.characterScopeMissingHeightClass
#print axioms LambertDigits.Distribution.characterScopeExcessIndependent
#print axioms LambertDigits.Distribution.characterScopeExcessLiminfPositive
