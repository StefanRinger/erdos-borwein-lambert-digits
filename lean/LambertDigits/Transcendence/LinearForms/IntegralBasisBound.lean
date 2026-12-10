import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionMatrix

/-! Constant of the fixed integral basis, solely from the existing
house-coordinate theorem. The proof contains no CW parameter choice. -/

noncomputable section

open scoped NumberField

namespace LambertDigits.Transcendence.LinearForms

attribute [local instance] Matrix.seminormedAddCommGroup

/-- A positive integral-basis constant chosen before every ν and B. -/
theorem exists_integralBasis_coordinate_bound (b : BakerPair) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ C * NumberField.house (α : b.K) := by
  classical
  have hraw : ∃ C : ℝ, ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ C * NumberField.house (α : b.K) := by
    refine ⟨?_, ?_⟩
    swap
    intro α i
    have hh := NumberField.house.basis_repr_norm_le_const_mul_house b.K α i
    simpa [cwIntegralBasis, NumberField.integralBasis_repr_apply, Int.norm_eq_abs] using hh
  obtain ⟨C, hC⟩ := hraw
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro α i
  exact (hC α i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (NumberField.house_nonneg (α : b.K)))

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.exists_integralBasis_coordinate_bound
