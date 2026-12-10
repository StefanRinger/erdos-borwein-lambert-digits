import LambertDigits.Profiles.Adaptive.SharpnessStatement
import LambertDigits.Profiles.Adaptive.SharpnessChosenGeometry
import LambertDigits.Profiles.Adaptive.SharpnessNotNormal

/-! # Sharpness of every prescribed sub-root derivative window -/

noncomputable section
open Real Filter
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). For every
prescribed positive W=o(sqrt x) and G>1, the single actual smooth profile
has the required derivative comparison and divergent root increments, but
its floor series is nonnormal for both factor counts in every integer base.
All geometric and arithmetic inputs are discharged by the construction.
-/
theorem windowSharpness : WindowSharpness := by
  intro W hWpos hW G hG
  obtain ⟨lower, hgeometry⟩ := sharpnessChosenGeometry W hWpos hW hG
  refine ⟨sharpnessActualProfile (sharpnessChosenStarts lower),
    hgeometry.smoothIncreasingTail, hgeometry.linearGrowth,
    hgeometry.derivativeComparison, hgeometry.rootIncrements, ?_⟩
  intro f hf B hB
  exact sharpnessChosenNotNormal lower hf hB

/-- Paper: rem:profile-window-sharpness (Remark F.34). The same
witness also satisfies the exact integer-endpoint floor-increment assertion
made in the construction, without changing W or imposing regularity on it.
-/
theorem windowSharpnessWithIntegerIncrements (W : ℝ → ℝ)
    (hWpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hW : Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0))
    {G : ℝ} (hG : 1 < G) :
    ∃ φ : ℝ → ℝ, SharpnessProfile W G φ ∧
      Tendsto (fun v : ℕ =>
        (⌊φ ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℝ) -
        (⌊φ (v : ℝ)⌋ : ℝ)) atTop atTop := by
  obtain ⟨lower, hgeometry⟩ := sharpnessChosenGeometry W hWpos hW hG
  refine ⟨sharpnessActualProfile (sharpnessChosenStarts lower),
    ⟨hgeometry.smoothIncreasingTail, hgeometry.linearGrowth,
      hgeometry.derivativeComparison, hgeometry.rootIncrements, ?_⟩,
    sharpnessChosenFloorRootIncrements lower⟩
  intro f hf B hB
  exact sharpnessChosenNotNormal lower hf hB

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.windowSharpness
#print axioms LambertDigits.Profiles.Adaptive.windowSharpnessWithIntegerIncrements
