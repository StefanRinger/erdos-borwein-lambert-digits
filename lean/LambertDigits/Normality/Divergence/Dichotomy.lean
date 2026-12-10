import LambertDigits.Normality.Divergence.ExponentialNormality
import LambertDigits.Normality.Divergence.ZeroEndpoints

/-! The exact independent/dependent-base dichotomy for the divergence class. -/
namespace LambertDigits.Normality.Divergence

/-- Paper: cor:dichotomy (Corollary 6.3), the complete equivalence for
    every base B≥3 and every signed divergence-class coefficient sequence. -/
theorem theoremDichotomy {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : IsMStarDiv a g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B := by
  constructor
  · exact independentOfNormal ha hB hg
  · exact theoremI_complete (by omega) hg

#print axioms theoremDichotomy
end LambertDigits.Normality.Divergence
