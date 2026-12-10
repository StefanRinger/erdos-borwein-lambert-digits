/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.DistanceCriterion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.DistanceSIClosed
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PartialAssembly
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoff
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PropPProof

/-! # Partially active AS: the final conditional and unconditional components

No new axioms are declared. The prime-only hypothesis in the AS interface
is discharged separately in `LambertDigits.Distribution.PartiallyActive` from the existing
three closed prime blocks.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface

/-- Paper: prop:AS-distance (Proposition E.12), the unconditional free-scale
distance criterion for arbitrary positive-domain multiplicative factors. -/
theorem distanceCriterion : DistanceCriterion :=
  distanceCriterion_of_si distanceSI propP

/-- Paper: thm:AS (Theorem E.1), one absolute multiplicative constant for
the entire family 0<κ≤1, κ≠1/2, from the prime-only block input. -/
theorem theoremASPartialUniform (hblocks : PrimeBlockInput) : TheoremASPartialUniform :=
  partialUniform_of_distance distanceCriterion (partialPrimeDistance hblocks)

/-- Paper: thm:AS (Theorem E.1), the requested fixed-density interface. -/
theorem theoremASPartial : PrimeBlockInput →
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1 / 2 : ℝ) → TheoremASPartial κ := by
  intro hblocks κ hκ hκone hhalf
  exact partialUniform_specialize (theoremASPartialUniform hblocks) hκ hκone hhalf

#check @distanceCriterion
#check @theoremASPartialUniform
#check @theoremASPartial
#print axioms distanceCriterion
#print axioms theoremASPartialUniform
#print axioms theoremASPartial

end LambertDigits.Correlation.Construction
