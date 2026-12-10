import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Main
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockInput

/-! # Closed assembly of the partially active AS theorem -/

namespace LambertDigits.Distribution

/-- Paper: as:twists, the prime-only input from the same three
closed prime blocks used in LambertDigits.Correlation.Natural.prime_distance_input.
-/
theorem primeBlockInput : LambertDigits.Correlation.Interface.PrimeBlockInput := LambertDigits.Correlation.Construction.primeBlockInput

/-- Paper: thm:AS (Theorem E.1), closed family with one absolute C. -/
theorem theoremASPartialUniform : LambertDigits.Correlation.Interface.TheoremASPartialUniform :=
  LambertDigits.Correlation.Construction.theoremASPartialUniform primeBlockInput

/-- Paper: thm:AS (Theorem E.1), closed partial-activity theorem. -/
theorem theoremASPartial :
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1 / 2 : ℝ) → LambertDigits.Correlation.Interface.TheoremASPartial κ :=
  LambertDigits.Correlation.Construction.theoremASPartial primeBlockInput

#check @primeBlockInput
#check @theoremASPartialUniform
#check @theoremASPartial
#print axioms primeBlockInput
#print axioms theoremASPartialUniform
#print axioms theoremASPartial

end LambertDigits.Distribution
