import LambertDigits.NumberFields.Binary.CommonField
import LambertDigits.NumberFields.Binary.CompositumSplitting

/-! # The actual compositum of two abstract number fields

The fields are first embedded into the concrete common splitting field.
Their image compositum has the expected degree and the correct splitting
law for the original fields, without an assumed embedding or ideal-count
invariance statement.
-/

noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'

namespace LambertDigits.NumberFields.Binary

section Image
variable (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E]
  [IsGalois ℚ K] [IsGalois ℚ E] (φ : K →ₐ[ℚ] E)

/-- Finite exceptions for comparing a field with its actual image. -/
def imageSplitExceptions : Finset ℕ :=
  normalSplitExceptions K ∪ normalSplitExceptions φ.fieldRange

/-- The literal original field and its image have the same complete
splitting condition outside explicit finite exceptions. -/
theorem completelySplit_image_iff {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ imageSplitExceptions K E φ) :
    p ∈ idealCompletelySplitPrimes φ.fieldRange ↔ p ∈ idealCompletelySplitPrimes K := by
  letI : Algebra K E := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  letI : IsGalois ℚ φ.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField φ)
  let Q : IdealPrimesAbove E p :=
    idealPrimeEnumeration E p ⟨0, idealPrimeNumber_pos E hp⟩
  have hK : p ∉ normalSplitExceptions K := fun h => hgood (mem_union_left _ h)
  have hF : p ∉ normalSplitExceptions φ.fieldRange := fun h => hgood (mem_union_right _ h)
  have hu : p ∉ idealRamifiedPrimes K := fun h => hK (mem_union_left _ h)
  have hf : p ∉ localFrobeniusExceptions K := fun h => hK (mem_union_right _ h)
  rw [← primeFrobenius_mem_fixing_iff φ.fieldRange hp hF Q,
    ← primeFrobenius_fixes_iff_split K E hp hu hf Q,
    IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ φ.fieldRange, primeFrobenius E hp Q x = x) ↔
    ∀ x : K, primeFrobenius E hp Q (φ x) = φ x
  constructor
  · intro h x
    exact h (φ x) ⟨x, rfl⟩
  · rintro h x ⟨y, rfl⟩
    exact h y

end Image

variable (K F : Type*) [Field K] [Field F] [NumberField K] [NumberField F]

/-- The genuine compositum, inside the actual common splitting field. -/
def commonCompositum : IntermediateField ℚ (CommonField K F) :=
  commonLeftField K F ⊔ commonRightField K F

instance commonCompositum_numberField : NumberField (commonCompositum K F) := inferInstance

instance commonCompositum_isGalois [IsGalois ℚ K] [IsGalois ℚ F] :
    IsGalois ℚ (commonCompositum K F) := by
  change IsGalois ℚ (commonLeftField K F ⊔ commonRightField K F : IntermediateField ℚ _)
  infer_instance

/-- The constructed compositum has twice the first degree when the
quadratic second field has no embedding into the first. -/
theorem commonCompositum_quadratic_degree [IsGalois ℚ K]
    (hF : Module.finrank ℚ F = 2) (hnot : ¬ Nonempty (F →ₐ[ℚ] K)) :
    Module.finrank ℚ (commonCompositum K F) = 2 * Module.finrank ℚ K := by
  have h := quadratic_compositum_degree (commonLeftField K F) (commonRightField K F)
    ((commonRightField_degree K F).trans hF) (commonRight_not_le_left K F hnot)
  simpa only [commonCompositum, commonLeftField_degree] using h

/-- The actual finite union for the original-field compositum splitting law. -/
def commonCompositumExceptions : Finset ℕ :=
  compositumSplitExceptions (commonLeftField K F) (commonRightField K F) ∪
    imageSplitExceptions K (CommonField K F) (commonLeftEmbedding K F) ∪
    imageSplitExceptions F (CommonField K F) (commonRightEmbedding K F)

/-- complete splitting in the genuinely constructed
compositum is exactly simultaneous complete splitting in the original fields.
-/
theorem commonCompositum_split_iff [IsGalois ℚ K] [IsGalois ℚ F]
    {p : ℕ} (hp : p.Prime) (hgood : p ∉ commonCompositumExceptions K F) :
    p ∈ idealCompletelySplitPrimes (commonCompositum K F) ↔
      p ∈ idealCompletelySplitPrimes K ∧ p ∈ idealCompletelySplitPrimes F := by
  have hC : p ∉ compositumSplitExceptions (commonLeftField K F) (commonRightField K F) :=
    fun h => hgood (mem_union_left _ (mem_union_left _ h))
  have hK : p ∉ imageSplitExceptions K (CommonField K F) (commonLeftEmbedding K F) :=
    fun h => hgood (mem_union_left _ (mem_union_right _ h))
  have hF : p ∉ imageSplitExceptions F (CommonField K F) (commonRightEmbedding K F) :=
    fun h => hgood (mem_union_right _ h)
  change p ∈ idealCompletelySplitPrimes
    (commonLeftField K F ⊔ commonRightField K F : IntermediateField ℚ _) ↔ _
  rw [completelySplit_compositum_iff _ _ hp hC]
  exact and_congr (completelySplit_image_iff K _ (commonLeftEmbedding K F) hp hK)
    (completelySplit_image_iff F _ (commonRightEmbedding K F) hp hF)

#print axioms completelySplit_image_iff
#print axioms commonCompositum_quadratic_degree
#print axioms commonCompositum_split_iff
end LambertDigits.NumberFields.Binary
