import LambertDigits.NumberFields.Binary.PrimitiveCharacterDetermination
import LambertDigits.NumberFields.Binary.QuadraticCharacterSplitting
import LambertDigits.NumberFields.Binary.CommonCompositum

/-! # Finiteness of the actual contained quadratic-character exceptions

A primitive quadratic character is determined by the large split primes
of its image field. The fixed number field has only finitely many
intermediate fields. This proves the required finite exception family
without a conductor-discriminant classification.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

abbrev CharacterCode := Σ q : ℕ, DirichletCharacter ℂ q

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- The arithmetic description of a primitive quadratic character
detected by the splitting primes of an actual intermediate field. -/
def DetectedQuadraticCharacter (x : CharacterCode) : Prop :=
  0 < x.1 ∧ x.2.IsPrimitive ∧ x.2.IsQuadratic ∧
    ∃ A : IntermediateField ℚ L, ∃ P : ℕ,
      ∀ p : ℕ, p.Prime → P < p →
        (p ∈ idealCompletelySplitPrimes A ↔ x.2 (p : ZMod x.1) = 1)

/-- A chosen image field, used only to inject the actual exception family. -/
def detectedCharacterField (x : {x : CharacterCode // DetectedQuadraticCharacter L x}) :
    IntermediateField ℚ L := Classical.choose x.property.2.2.2

theorem detectedCharacterField_spec (x : {x : CharacterCode // DetectedQuadraticCharacter L x}) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
      (p ∈ idealCompletelySplitPrimes (detectedCharacterField L x) ↔
        x.val.2 (p : ZMod x.val.1) = 1) := Classical.choose_spec x.property.2.2.2

/-- No two distinct primitive characters are detected by the same actual field. -/
theorem detectedCharacterField_injective : Function.Injective (detectedCharacterField L) := by
  intro x y heq
  obtain ⟨Px, hx⟩ := detectedCharacterField_spec L x
  obtain ⟨Py, hy⟩ := detectedCharacterField_spec L y
  apply Subtype.ext
  apply primitive_characters_eq_of_large_primes x.property.1 y.property.1
    x.val.2 y.val.2 x.property.2.1 y.property.2.1 (max (max Px Py) (max x.val.1 y.val.1))
  intro p hp hlarge
  have hPx : Px < p := (le_max_left Px Py).trans (le_max_left _ _) |>.trans_lt hlarge
  have hPy : Py < p := (le_max_right Px Py).trans (le_max_left _ _) |>.trans_lt hlarge
  have hxp : x.val.1 < p := (le_max_left x.val.1 y.val.1).trans (le_max_right _ _) |>.trans_lt hlarge
  have hyp : y.val.1 < p := (le_max_right x.val.1 y.val.1).trans (le_max_right _ _) |>.trans_lt hlarge
  apply quadratic_character_value_eq_of_one_iff x.property.1 y.property.1 hp hxp hyp
    x.val.2 y.val.2 x.property.2.2.1 y.property.2.2.1
  rw [← hx p hp hPx, ← hy p hp hPy, heq]

/-- The detected primitive character set is finite for the actual fixed field. -/
theorem detectedQuadraticCharacters_finite : {x : CharacterCode | DetectedQuadraticCharacter L x}.Finite := by
  letI : Finite (IntermediateField ℚ L) := Finite.of_injective
    IsGalois.intermediateFieldEquivSubgroup
    IsGalois.intermediateFieldEquivSubgroup.injective
  letI : Finite {x : CharacterCode // DetectedQuadraticCharacter L x} :=
    Finite.of_injective (detectedCharacterField L) (detectedCharacterField_injective L)
  apply Set.finite_coe_iff.mp
  change Finite {x : CharacterCode // DetectedQuadraticCharacter L x}
  infer_instance

/-- The genuine finite exceptional family. It may also contain the
principal primitive character; this harmless extra member avoids a
separate boundary case in later finite uniformity arguments. -/
def containedCharacterExceptions : Finset CharacterCode :=
  (detectedQuadraticCharacters_finite L).toFinset

/-- A literal embedded quadratic character field belongs to the actual
finite exception family. No bound on its conductor is assumed. -/
theorem mem_containedCharacterExceptions {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hembed : Nonempty (quadraticCharacterField q χ →ₐ[ℚ] L)) :
    (⟨q, χ⟩ : CharacterCode) ∈ containedCharacterExceptions L := by
  rw [containedCharacterExceptions, Set.Finite.mem_toFinset]
  obtain ⟨φ⟩ := hembed
  let S := quadraticCharacterExceptions q χ ∪
    imageSplitExceptions (quadraticCharacterField q χ) L φ
  refine ⟨NeZero.pos q, hprimitive, hquad, φ.fieldRange, S.sup id, ?_⟩
  intro p hp hlarge
  have hnot : p ∉ S := fun hs => (not_le_of_gt hlarge) (Finset.le_sup (f := id) hs)
  have hchar : p ∉ quadraticCharacterExceptions q χ := fun hs => hnot (mem_union_left _ hs)
  have himage : p ∉ imageSplitExceptions (quadraticCharacterField q χ) L φ :=
    fun hs => hnot (mem_union_right _ hs)
  exact (completelySplit_image_iff (quadraticCharacterField q χ) L φ hp himage).trans
    (quadraticCharacter_split_iff q χ hp hchar)

/-- Outside this one fixed finite family, the actual quadratic field
cannot embed into the given number field. -/
theorem not_embeds_of_not_mem_containedCharacterExceptions {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hnot : (⟨q, χ⟩ : CharacterCode) ∉ containedCharacterExceptions L) :
    ¬Nonempty (quadraticCharacterField q χ →ₐ[ℚ] L) :=
  fun h => hnot (mem_containedCharacterExceptions L χ hprimitive hquad h)

#print axioms detectedQuadraticCharacters_finite
#print axioms mem_containedCharacterExceptions
#print axioms not_embeds_of_not_mem_containedCharacterExceptions
end LambertDigits.NumberFields.Binary
