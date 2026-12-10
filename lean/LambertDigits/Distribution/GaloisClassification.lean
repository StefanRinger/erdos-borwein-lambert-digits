import LambertDigits.Partial.GaloisClassification
import LambertDigits.Distribution.PartiallyActive
import LambertDigits.Distribution.FullyActive

/-! # The complete original Galois classification with all providers discharged -/
noncomputable section
open scoped Classical NumberField
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois (Corollary 9.13), the complete integer-base
classification with the higher binary family included.
-/
theorem galoisIntegerClassification (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
        (Module.finrank ℚ K + 1) B :=
  LambertDigits.Partial.galoisIntegerClassification theoremAS_fullyActive
    theoremASPartialUniform K B hB

/-- Paper: cor:galois (Corollary 9.13), the complete integer and
noninteger Pisot classification.
-/
theorem galoisClassification :
    (∀ B : ℕ, 2 ≤ B →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
          (Module.finrank ℚ K + 1) B)) ∧
    (∀ β : ℝ, LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β →
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Applications.Classical.idealLambertValue K β)) :=
  LambertDigits.Partial.galoisClassification theoremAS_fullyActive theoremASPartialUniform K

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.galoisIntegerClassification
#print axioms LambertDigits.Distribution.galoisClassification
