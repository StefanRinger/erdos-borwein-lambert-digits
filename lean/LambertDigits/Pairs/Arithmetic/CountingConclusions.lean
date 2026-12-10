import LambertDigits.Probability.ArrayPaper
import LambertDigits.Probability.WindowDistribution
import LambertDigits.Probability.InitialArrayWindow
import LambertDigits.Probability.InitialArrayTailDistribution

/-! # The asymptotic cell theorem with separate entropy and square costs -/
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: counting:cell-theorem, the actual mean
intensity gives the collision lower bound without a pair upper input.
-/
alias countingCollisionLower := LambertDigits.Probability.array_mean_collision_little_o

/-- Paper: counting:cell-theorem, the variable
predetermined targets retain the literal first-moment hypothesis.
-/
alias countingVariableCollisionLower := LambertDigits.Probability.array_variable_collision_little_o

/-- Paper: counting:cell-theorem, the limsup
intensity condition suffices for the void lower bound.
-/
alias countingVoidLower := LambertDigits.Probability.array_void_liminf_littleO

/-- Paper: counting:cell-theorem, the positive pair
excess and first moment force the compensator error to zero.
-/
alias countingCompensatorConvergence := LambertDigits.Probability.array_compensator_little_o

/-- Paper: counting:cell-theorem, every admissible
joint window has vanishing averaged absolute conditional Fourier error.
-/
alias countingJointWindowConvergence := LambertDigits.Probability.array_window_little_o

/-- Paper: counting:cell-theorem, the corresponding
actual joint window distributions converge weakly.
-/
alias countingJointWindowWeakConvergence := LambertDigits.Probability.array_window_weak

/-- Paper: counting:cell-theorem, the same genuine
joint window theorem permits a general measurable initial parameter.
-/
alias countingInitialJointWindowConvergence := LambertDigits.Probability.initial_array_window_little_o

/-- Paper: counting:cell-theorem, weak convergence
with a measurable initial parameter and eventual integrability.
-/
alias countingInitialJointWindowWeakConvergence := LambertDigits.Probability.initial_array_window_weak_little_o_tail

end LambertDigits.Pairs.Arithmetic
