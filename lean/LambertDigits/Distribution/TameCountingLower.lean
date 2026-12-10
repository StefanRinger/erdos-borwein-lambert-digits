import LambertDigits.Pairs.Arithmetic.TamePlusLower
import LambertDigits.Pairs.Arithmetic.TameMinusExcess
import LambertDigits.Pairs.Arithmetic.TameMinusVoids

/-! # Both tame signs have their own correlation-free counting lower bounds -/
namespace LambertDigits.Distribution

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
-/
alias tamePlusCollisionMeanLower := LambertDigits.Pairs.Arithmetic.tamePlusCollisionMeanLower

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
-/
alias tamePlusCumulativeLiminf := LambertDigits.Pairs.Arithmetic.tamePlusCumulativeLiminf

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-plus extension.
-/
alias tamePlusVoidLower := LambertDigits.Pairs.Arithmetic.tamePlusVoidLower

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-plus extension.
-/
alias tamePlusVoidNaturalLiminf := LambertDigits.Pairs.Arithmetic.tamePlusVoidNaturalLiminf

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-minus extension.
-/
alias tameMinusCollisionMeanLower := LambertDigits.Pairs.Arithmetic.tameMinusCollisionMeanLower

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-minus extension.
-/
alias tameMinusCumulativeLower := LambertDigits.Pairs.Arithmetic.tameMinusPairsLower

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-minus extension.
-/
alias tameMinusDyadicNonvalues := LambertDigits.Pairs.Arithmetic.tameMinusDyadicNonvalues

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), tame-minus extension.
-/
alias tameMinusNaturalNonvalues := LambertDigits.Pairs.Arithmetic.tameMinusNaturalNonvalues

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), explicit Omega-minus.
-/
alias bigOmegaMinusNonvalues := LambertDigits.Pairs.Arithmetic.bigOmegaMinusNonvalues

end LambertDigits.Distribution
