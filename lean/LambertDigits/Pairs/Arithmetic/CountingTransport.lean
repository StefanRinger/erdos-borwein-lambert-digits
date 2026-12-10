import LambertDigits.Probability.Budget
import LambertDigits.Probability.BudgetCountable
import LambertDigits.Probability.ProjectionCountable
import LambertDigits.Probability.ProjectionData
import LambertDigits.Probability.Antipinning

/-! # The exact transport and antipinning heads of the counting appendix

These are type-identical canonical exports of the already proved pure
counting library. In particular, the true joint source is not replaced by
the independent product used only to define its reference law.
-/
noncomputable section
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: counting:cell-transport, finite alphabets.
-/
alias countingEntropyBudgetFinite := LambertDigits.Probability.budget_finite

/-- Paper: counting:cell-transport, countable alphabets
with their genuine marginal Shannon entropies and the stated factor two.
-/
alias countingEntropyBudgetCountable := LambertDigits.Probability.budget_countable

/-- Paper: counting:cell-transport, KL contraction
under the literal finite-image projection.
-/
alias countingProjectionEntropy := LambertDigits.Probability.MassSourceField.projection_kbar_le

/-- Paper: counting:cell-transport, the conditional
square sum is recomputed in the coarser list filtration.
-/
alias countingProjectionSquares := LambertDigits.Probability.MassSourceField.projection_s2_mean_le

/-- Paper: counting:cell-transport, exact reference
hit probabilities are preserved.
-/
alias countingProjectionReference := LambertDigits.Probability.MassSourceField.projection_reference_hits

/-- Paper: counting:cell-transport, every actual
cell count agrees pointwise before and after the projection.
-/
alias countingProjectionCounts := LambertDigits.Probability.MassSourceField.projection_n

/-- Paper: counting:cell-transport, the incidence and
codegree bounds remain those of the true projected lists.
-/
alias countingProjectionGeometry := LambertDigits.Probability.MassSourceField.projection_geometry

/-- Paper: counting:cell-transport, the genuine
antipinning estimate with the original incidence and entropy constants.
-/
alias countingAntipinning := LambertDigits.Probability.ReadField.antipinning

end LambertDigits.Pairs.Arithmetic
