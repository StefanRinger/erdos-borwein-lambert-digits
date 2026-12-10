import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceLower
import LambertDigits.Pairs.Arithmetic.CountingTransport
import LambertDigits.Pairs.Arithmetic.CountingStopped
import LambertDigits.Pairs.Arithmetic.CountingConclusions

/-! # Closed arithmetic lower bounds and the canonical counting kernel -/
namespace LambertDigits.Distribution

/-- Paper: prop:arith-interface (Proposition 3.3(i),(iii)). No correlation or upper-pair input remains in this lower-bound head.
-/
alias arithmeticCountingLowerBounds := LambertDigits.Pairs.Arithmetic.arithmeticCountingLowerBounds

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
-/
alias arithmeticCollisionMeanLower := LambertDigits.Pairs.Arithmetic.arithmeticCollisionMeanLower

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
-/
alias arithmeticCumulativeLiminf := LambertDigits.Pairs.Arithmetic.arithmeticCumulativeLiminf

/-- Paper: prop:arith-interface (Proposition 3.3(iii)).
-/
alias arithmeticVoidDyadicLiminf := LambertDigits.Pairs.Arithmetic.arithmeticVoidDyadicLiminf

/-- Paper: prop:arith-interface (Proposition 3.3(iii)).
-/
alias arithmeticVoidNaturalLiminf := LambertDigits.Pairs.Arithmetic.arithmeticVoidNaturalLiminf

/-- Paper: counting:cell-transport.
-/
alias cellEntropyBudget := LambertDigits.Pairs.Arithmetic.countingEntropyBudgetCountable

/-- Paper: counting:cell-transport.
-/
alias cellProjectionEntropy := LambertDigits.Pairs.Arithmetic.countingProjectionEntropy

/-- Paper: counting:cell-transport.
-/
alias cellProjectionSquares := LambertDigits.Pairs.Arithmetic.countingProjectionSquares

/-- Paper: counting:cell-transport.
-/
alias cellAntipinning := LambertDigits.Pairs.Arithmetic.countingAntipinning

/-- Paper: counting:stopped-poisson.
-/
alias stoppedCellEntropyTheta := LambertDigits.Pairs.Arithmetic.countingStoppedEntropyTheta

/-- Paper: counting:stopped-poisson.
-/
alias stoppedCellEntropy := LambertDigits.Pairs.Arithmetic.countingStoppedEntropy

/-- Paper: counting:stopped-poisson.
-/
alias stoppedCellMaster := LambertDigits.Pairs.Arithmetic.countingStoppedMaster

/-- Paper: counting:cell-theorem.
-/
alias cellCollisionLower := LambertDigits.Pairs.Arithmetic.countingCollisionLower

/-- Paper: counting:cell-theorem.
-/
alias cellVoidLower := LambertDigits.Pairs.Arithmetic.countingVoidLower

/-- Paper: counting:cell-theorem.
-/
alias cellJointWindowConvergence := LambertDigits.Pairs.Arithmetic.countingJointWindowConvergence

/-- Paper: counting:cell-theorem.
-/
alias cellJointWindowWeakConvergence := LambertDigits.Pairs.Arithmetic.countingJointWindowWeakConvergence

/-- Paper: counting:entropy-response (Equation (the corresponding statement)), within B.3.
-/
alias cellEntropyResponse := LambertDigits.Pairs.Arithmetic.countingEntropyResponse

end LambertDigits.Distribution
