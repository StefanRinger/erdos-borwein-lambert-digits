import LambertDigits.Profiles.Adaptive.CenteredProfileSequence
import Mathlib.MeasureTheory.Function.Floor

/-! # Exact readback and measurability of the actual centered integer profiles -/
noncomputable section
open Real MeasureTheory
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The signed floor reconstructs every natural counter value exactly.
-/
theorem centeredProfileIndexAtCounter (v k : ℕ) (hv : 0 < v) :
    centeredProfileIndex v (((k : ℝ) - (v : ℝ)) / sqrt (v : ℝ)) = k := by
  have hroot : sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hv)).ne'
  have hcast : (k : ℝ) - (v : ℝ) = (((k : ℤ) - (v : ℤ) : ℤ) : ℝ) := by norm_cast
  unfold centeredProfileIndex
  rw [div_mul_cancel₀ _ hroot, hcast, Int.floor_intCast]
  omega

/-- Paper: prop:bounded (Proposition F.33), Step 2.
No bound or distributional assumption is required for exact readback.
-/
theorem centeredProfileAtCounter (ψ : ℕ → ℤ) (v k : ℕ) (hv : 0 < v) :
    centeredProfile ψ v (((k : ℝ) - (v : ℝ)) / sqrt (v : ℝ)) = ψ k - ψ v := by
  unfold centeredProfile
  rw [centeredProfileIndexAtCounter v k hv]

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem centeredProfileIndexMeasurable (v : ℕ) : Measurable (centeredProfileIndex v) := by
  have hf : Measurable (fun x : ℝ => ⌊x * sqrt (v : ℝ)⌋) :=
    Int.measurable_floor.comp (continuous_id.mul_const _).measurable
  have hn : Measurable (fun z : ℤ => ((v : ℤ) + z).toNat) := measurable_of_countable _
  exact hn.comp hf

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The finitely many arbitrary profile values are measurable as well.
-/
theorem centeredProfileMeasurable (ψ : ℕ → ℤ) (v : ℕ) :
    Measurable (centeredProfile ψ v) := by
  have hψ : Measurable (fun n : ℕ => ψ n - ψ v) := measurable_of_countable _
  exact hψ.comp (centeredProfileIndexMeasurable v)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileIndexAtCounter
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileAtCounter
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileIndexMeasurable
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileMeasurable
