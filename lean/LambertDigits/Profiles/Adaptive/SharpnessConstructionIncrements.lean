import LambertDigits.Profiles.Adaptive.SharpnessConstructionGeometry
import LambertDigits.Profiles.Adaptive.SharpnessIntegerIncrements

/-! # Exact integer-window increments of the actual sharpness profile -/
noncomputable section
open Real Filter
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), the single
actual construction has divergent root increments at the integer endpoints.
-/
theorem sharpnessActualIntegerRootIncrements {starts : ℕ → ℕ}
    (hs : StrictMono starts) :
    Tendsto (fun v : ℕ =>
      sharpnessActualProfile starts ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ) -
        sharpnessActualProfile starts (v : ℝ)) atTop atTop :=
  sharpnessIntegerRootIncrementsDiverge (sharpnessActualRadiusPositive starts)
    (sharpnessActualRadiusSmall starts)
    (fun n => sharpnessStageAmplitudeRealPositive (sharpnessStageIndex starts n))
    (sharpnessStageValuesTendsto hs sharpnessStageAmplitudeTendsto)

/-- Paper: rem:profile-window-sharpness (Remark F.34), flooring the
actual profile changes each increment by less than one; the exact integer
coefficient increments therefore diverge as asserted in the remark.
-/
theorem sharpnessActualFloorRootIncrements {starts : ℕ → ℕ}
    (hs : StrictMono starts) :
    Tendsto (fun v : ℕ =>
      (⌊sharpnessActualProfile starts ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℝ) -
        (⌊sharpnessActualProfile starts (v : ℝ)⌋ : ℝ)) atTop atTop := by
  have hmain : Tendsto (fun v : ℕ =>
      sharpnessActualProfile starts ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ) -
        sharpnessActualProfile starts (v : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_right atTop (- (1 : ℝ))
        (sharpnessActualIntegerRootIncrements hs)
  apply tendsto_atTop_mono' atTop _ hmain
  apply Eventually.of_forall
  intro v
  have hleft := Int.lt_floor_add_one
    (sharpnessActualProfile starts ((v + ⌊sqrt (v : ℝ)⌋₊ : ℕ) : ℝ))
  have hright := Int.floor_le (sharpnessActualProfile starts (v : ℝ))
  linarith

end LambertDigits.Profiles.Adaptive
