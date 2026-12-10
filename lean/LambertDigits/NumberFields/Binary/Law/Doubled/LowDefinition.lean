import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.OriginalArcPairs

/-! # The original low term at twice the width

Case II. This definition retains the complete original
marked source. For local phase period one it is the unsigned half-arc term.
-/
noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.Doubled
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

def originalArcLowContribution (r R γ : ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X),
    ∑ n ∈ originalMarkedSources d r R γ b u,
      LambertDigits.Additive.arcResidueKernel t (doubleWidth X) (originalPairDefect d r n b)

end LambertDigits.NumberFields.Binary.Law.Doubled
