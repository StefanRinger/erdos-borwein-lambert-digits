import LambertDigits.Profiles.Adaptive.PositiveFrameAssembly
import LambertDigits.Profiles.Adaptive.PositiveFrameworkNormality
import LambertDigits.Profiles.Adaptive.Assumptions

/-! # Diverging spread: normality and every actual word-deficit limit -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), the complete diverging-spread
conclusion at every real scale and every positive word length.
-/
theorem divergingSpreadNormalityAndDeficits
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ∧
      ∀ r : ℕ, 1 ≤ r → Tendsto (LambertDigits.Foundations.Entropy.wordDeficit B r (profileSeries B f ψ))
        atTop (𝓝 0) :=
  PositiveFramework.normalityAndDeficitsFromFrame hB (profileSeries B f ψ)
    (Adaptive.positiveFrameHypotheses hf hK hs hB) (fun _ => rfl) rfl

/-- Paper: prop:positive (Proposition F.32), the contract
is supplied by the complete concrete frame, with no remaining hypothesis.
-/
theorem positiveSpreadNormality : PositiveSpreadNormality := by
  intro f ψ N c Γ s B hf hK hB hs
  exact (divergingSpreadNormalityAndDeficits hf hK hs hB).1

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.divergingSpreadNormalityAndDeficits
#print axioms LambertDigits.Profiles.Adaptive.positiveSpreadNormality
