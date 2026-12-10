import LambertDigits.Profiles.Adaptive.WindowSharpness

/-! # The sharpness remark as an assumption-free assembly endpoint -/

noncomputable section
open Real Filter
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem profileWindowSharpness : LambertDigits.Profiles.Adaptive.WindowSharpness :=
  LambertDigits.Profiles.Adaptive.windowSharpness

/-- Paper: rem:profile-window-sharpness (Remark F.34).
The same constructed profile has divergent floor increments
on the exact integer square-root windows specified in the proof.
-/
theorem profileWindowSharpnessWithIntegerIncrements (W : ℝ → ℝ)
    (hWpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hW : Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0))
    {G : ℝ} (hG : 1 < G) :
    ∃ φ : ℝ → ℝ, LambertDigits.Profiles.Adaptive.SharpnessProfile W G φ ∧
      Tendsto (fun v : ℕ =>
        (⌊φ ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℝ) -
        (⌊φ (v : ℝ)⌋ : ℝ)) atTop atTop :=
  LambertDigits.Profiles.Adaptive.windowSharpnessWithIntegerIncrements W hWpos hW hG

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.profileWindowSharpness
#print axioms LambertDigits.Distribution.profileWindowSharpnessWithIntegerIncrements
