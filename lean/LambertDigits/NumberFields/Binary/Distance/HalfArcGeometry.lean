import LambertDigits.NumberFields.Binary.Distance.Conditions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions

/-! # Exact geometry of the two half arcs

outside the integer arc, failure of the doubled
integer gap places the original frequency in the actual half arc.
-/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Binary.Distance

/-- The excluded integer arc resolves the parity of the nearest doubled integer. -/
theorem half_near_of_not_double_gap {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ θ)
    (hdouble : ¬ LambertDigits.Collision.distanceOfIntegers δ (2 * θ)) :
    LambertDigits.Correlation.Interface.PhaseDistanceAtMost δ (θ - 1 / 2) := by
  change ¬ ∀ k : ℤ, δ ≤ |2 * θ - (k : ℝ)| at hdouble
  push_neg at hdouble
  obtain ⟨k, hk⟩ := hdouble
  have hrem0 := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
  have hrem2 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
  have hcases : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hcases with he | ho
  · have harg : 2 * θ - (k : ℝ) = 2 * (θ - ((k / 2 : ℤ) : ℝ)) := by
      conv_lhs => rw [he]
      push_cast
      ring
    have hi := hgap (k / 2)
    rw [harg, abs_mul] at hk
    norm_num at hk
    exact (by linarith : False).elim
  · refine ⟨k / 2, ?_⟩
    have harg : 2 * θ - (k : ℝ) = 2 * (θ - 1 / 2 - ((k / 2 : ℤ) : ℝ)) := by
      conv_lhs => rw [ho]
      push_cast
      ring
    rw [harg, abs_mul] at hk
    norm_num at hk
    linarith

#print axioms half_near_of_not_double_gap
end LambertDigits.NumberFields.Binary.Distance
