import LambertDigits.Partial.GaloisNatural
import LambertDigits.Applications.Natural.GaloisClassification

/-! # The completed original Galois classification

Only the higher binary family is added to the existing classification.
Its arithmetic input is the original partially active natural circle law.
-/
noncomputable section
open scoped Classical NumberField
universe u
namespace LambertDigits.Partial

/-- Paper: cor:galois (Corollary 9.13), the higher binary resonance, with every integer base retained.
-/
theorem galoisIntegerClassification
    (hFull : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (hPartial : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
        (Module.finrank ℚ K + 1) B := by
  by_cases hex : B = 2 ∧ ∃ s : ℕ, 2 ≤ s ∧ Module.finrank ℚ K + 1 = 2 ^ s
  · obtain ⟨rfl, s, hs, hdegree⟩ := hex
    have hnot : ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
      simpa only [pow_one, Nat.cast_ofNat] using
        galoisBinaryNotNormal K hPartial s hs hdegree 1 (by decide)
    have hdep : ¬ LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
        (Module.finrank ℚ K + 1) 2 := by
      intro hi
      apply hi 1 s (by decide) (by omega)
      simpa only [pow_one] using hdegree
    exact iff_of_false hnot hdep
  · exact LambertDigits.Applications.Natural.galoisIntegerClassificationExceptHigherBinaryResonance
      hFull K B hB hex

/-- Paper: cor:galois (Corollary 9.13), the complete integer and
noninteger Pisot classification with the higher binary exception removed.
-/
theorem galoisClassification
    (hFull : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (hPartial : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    (∀ B : ℕ, 2 ≤ B →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ)) ↔
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent
          (Module.finrank ℚ K + 1) B)) ∧
    (∀ β : ℝ, LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β →
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Applications.Classical.idealLambertValue K β)) :=
  ⟨fun B hB => galoisIntegerClassification hFull hPartial K B hB,
    fun β hβ hnotint => LambertDigits.Applications.Natural.galoisPisotNormal K β hβ hnotint⟩

end LambertDigits.Partial
#print axioms LambertDigits.Partial.galoisIntegerClassification
#print axioms LambertDigits.Partial.galoisClassification
