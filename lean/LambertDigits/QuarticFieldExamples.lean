import LambertDigits.NumberFields.Examples.QuarticNormality

/-! # The three quartic examples
-/

noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.NumberFields.Examples
open scoped Classical NumberField

namespace LambertDigits
variable (K : Type*) [Field K] [NumberField K]

/-- `rem:field-examples` (9.10), a quartic field
with splitting-field group A4 has active values exactly `{2,5}` and its
ideal Lambert value is normal in every integer base at least two.
-/
theorem quartic_alternating_values_and_normality
    (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* alternatingGroup (Fin 4)) :
    valueSet K = {2, 5} ∧ ∀ B : ℕ, 2 ≤ B →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hv := quartic_A4_values K hdegree e
  refine ⟨hv, fun B hB => ?_⟩
  apply idealLambert_normal_of_coprime_active_values K hB (u := 2) (v := 5)
  · rw [hv]; decide
  · rw [hv]; decide
  · decide

/-- `rem:field-examples` (9.10), a quartic field
with splitting-field group D4 has active values exactly `{3,5}` and its
ideal Lambert value is normal in every integer base at least two.
-/
theorem quartic_dihedral_values_and_normality
    (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* DihedralGroup 4) :
    valueSet K = {3, 5} ∧ ∀ B : ℕ, 2 ≤ B →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hv := quartic_D4_values K hdegree e
  refine ⟨hv, fun B hB => ?_⟩
  apply idealLambert_normal_of_coprime_active_values K hB (u := 3) (v := 5)
  · rw [hv]; decide
  · rw [hv]; decide
  · decide

/-- `rem:field-examples` (9.10), a quartic field
with splitting-field group has active values exactly `{2,3,5}` and its
ideal Lambert value is normal in every integer base at least two.
-/
theorem quartic_symmetric_values_and_normality
    (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* Equiv.Perm (Fin 4)) :
    valueSet K = {2, 3, 5} ∧ ∀ B : ℕ, 2 ≤ B →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) := by
  have hv := quartic_S4_values K hdegree e
  refine ⟨hv, fun B hB => ?_⟩
  apply idealLambert_normal_of_coprime_active_values K hB (u := 2) (v := 5)
  · rw [hv]; decide
  · rw [hv]; decide
  · decide

#print axioms quartic_alternating_values_and_normality
#print axioms quartic_dihedral_values_and_normality
#print axioms quartic_symmetric_values_and_normality

end LambertDigits
