import LambertDigits.Profiles.Adaptive.SharpnessChosenSchedule
import LambertDigits.Profiles.Adaptive.SharpnessConstructionIncrements

/-! # Geometric properties of the actual diagonal schedule -/

noncomputable section
open Real Filter
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The chosen
integer cell masses are literally those of the common actual profile.
-/
theorem sharpnessChosenActualMass (lower : ℕ → ℕ) :
    sharpnessActualCellMassZ (sharpnessChosenStarts lower) =
      sharpnessChosenIntegers lower := rfl

/-- Paper: rem:profile-window-sharpness (Remark F.34). The true floor
profile agrees exactly with the coefficients in the arithmetic comparison.
-/
theorem sharpnessChosenActualCoefficients (lower : ℕ → ℕ) :
    (fun n : ℕ => ⌊sharpnessActualProfile (sharpnessChosenStarts lower) (n : ℝ)⌋) =
      sharpnessCoefficients (sharpnessChosenIntegers lower)
        (sharpnessChosenRadii lower) (sharpnessChosenRadiusPositive lower) := by
  exact sharpnessActualCoefficients (sharpnessChosenStarts lower)

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
chosen schedule satisfies all geometric conclusions for the given window.
-/
theorem sharpnessChosenGeometry (W : ℝ → ℝ)
    (hWpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hW : Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0))
    {G : ℝ} (hG : 1 < G) :
    ∃ lower : ℕ → ℕ,
      SharpnessGeometry W G (sharpnessActualProfile (sharpnessChosenStarts lower)) := by
  obtain ⟨lower, _, hgeometry⟩ := sharpnessActualGeometryThresholds W hWpos hW hG
  exact ⟨lower, hgeometry _ (sharpnessChosenStartsStrictMono lower)
    (fun k _ => (sharpnessChosenStartsLower lower k).2)
    (fun k => (sharpnessChosenStartsLower lower k).1)⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34). The same
actual chosen coefficients have divergent integer square-root increments.
-/
theorem sharpnessChosenFloorRootIncrements (lower : ℕ → ℕ) :
    Tendsto (fun v : ℕ =>
      (⌊sharpnessActualProfile (sharpnessChosenStarts lower)
        ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℝ) -
      (⌊sharpnessActualProfile (sharpnessChosenStarts lower) (v : ℝ)⌋ : ℝ))
      atTop atTop :=
  sharpnessActualFloorRootIncrements (sharpnessChosenStartsStrictMono lower)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenGeometry
#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenActualCoefficients
#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenFloorRootIncrements
