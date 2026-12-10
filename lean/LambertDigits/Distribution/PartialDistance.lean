import LambertDigits.Distribution.LiteralPrimeDistance
import LambertDigits.Distribution.PartiallyActive

/-! Closed correlation conclusions in Proposition.
-/
noncomputable section
open Filter LambertDigits.Correlation.Interface LambertDigits.Partial
open scoped Classical Topology BigOperators
namespace LambertDigits.Distribution

/-- Paper: prop:partial-import (Proposition C.1), both correlation intervals
and the full progression range.
-/
theorem partialImportCorrelation :
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1 / 2 : ℝ) → TheoremASPartial κ :=
  theoremASPartial

/-- Paper: prop:partial-import (Proposition C.1), no separate upper-density hypothesis.
-/
theorem partialImportUniformPositiveDensity :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ : ℝ, 0 < κ → κ ≠ (1 / 2 : ℝ) → LambertDigits.Correlation.Interface.PartialCorrelationBound C κ :=
  @LambertDigits.Partial.partialImportUniformPositiveDensity theoremASPartialUniform

end LambertDigits.Distribution
