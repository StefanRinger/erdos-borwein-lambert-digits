import LambertDigits.NumberFields.Examples.LinearExamples
import LambertDigits.NumberFields.Binary.FieldGroup

/-! # The stabilizer criterion for the given number field

`rem:field-examples`: identify the stabilizer fixed field of an actual
primitive-polynomial root with the original number field, then apply the
faithful transitive criterion. No realization hypothesis is introduced.
-/
noncomputable section
open LambertDigits.NumberFields.Ideals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Examples
variable (K : Type*) [Field K] [NumberField K]

/-- The actual embedding corresponding to a specified primitive-polynomial root. -/
def rootEmbedding (x : FieldRoots K) : K →ₐ[ℚ] FieldSplittingField K :=
  (embeddingsEquivRoots K (FieldSplittingField K) (fieldPowerBasis K)).symm x

/-- This embedding sends the primitive generator to the specified root. -/
theorem rootEmbedding_gen (x : FieldRoots K) :
    rootEmbedding K x (fieldPowerBasis K).gen = (x : FieldSplittingField K) := by
  have h := (embeddingsEquivRoots K (FieldSplittingField K) (fieldPowerBasis K)).apply_symm_apply x
  exact congrArg Subtype.val h

/-- The point stabilizer is exactly the subgroup fixing the embedded original field. -/
theorem rootEmbedding_fixingSubgroup (x : FieldRoots K) :
    (rootEmbedding K x).fieldRange.fixingSubgroup =
      MulAction.stabilizer (FieldGaloisGroup K) x := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff,
    MulAction.mem_stabilizer_iff (G := FieldGaloisGroup K) (a := x) (g := σ)]
  constructor
  · intro h
    apply Subtype.ext
    change σ (x : FieldSplittingField K) = (x : FieldSplittingField K)
    rw [← rootEmbedding_gen K x]
    exact h _ ⟨(fieldPowerBasis K).gen, rfl⟩
  · intro h y hy
    obtain ⟨z, rfl⟩ := hy
    have he : σ.toAlgHom.comp (rootEmbedding K x) = rootEmbedding K x := by
      apply (fieldPowerBasis K).algHom_ext
      change σ (rootEmbedding K x (fieldPowerBasis K).gen) =
        rootEmbedding K x (fieldPowerBasis K).gen
      rw [rootEmbedding_gen]
      exact congrArg Subtype.val h
    exact congrArg (fun f : K →ₐ[ℚ] FieldSplittingField K => f z) he

/-- The original number field is the actual orbit field, up to its canonical embedding. -/
def numberFieldRootOrbitEquiv (x : FieldRoots K) :
    K ≃ₐ[ℚ] LambertDigits.NumberFields.Ideals.orbitField (F := ℚ) (E := FieldSplittingField K) x := by
  have he : (rootEmbedding K x).fieldRange =
      LambertDigits.NumberFields.Ideals.orbitField (F := ℚ) (E := FieldSplittingField K) x := by
    rw [← IsGalois.fixedField_fixingSubgroup (rootEmbedding K x).fieldRange,
      rootEmbedding_fixingSubgroup]
    rfl
  exact (rootEmbedding K x).equivFieldRange.trans (IntermediateField.equivOfEq he)

/-- `rem:field-examples`: the given field is Galois precisely when its point stabilizer is trivial.
-/
theorem numberField_isGalois_iff_stabilizer_eq_bot (x : FieldRoots K) :
    IsGalois ℚ K ↔ MulAction.stabilizer (FieldGaloisGroup K) x = ⊥ :=
  by
    letI : FaithfulSMul (FieldSplittingField K ≃ₐ[ℚ] FieldSplittingField K) (FieldRoots K) :=
      LambertDigits.NumberFields.Binary.fieldRootActionFaithful K
    letI : MulAction.IsPretransitive
        (FieldSplittingField K ≃ₐ[ℚ] FieldSplittingField K) (FieldRoots K) :=
      LambertDigits.NumberFields.Binary.fieldRootActionTransitive K
    exact (numberFieldRootOrbitEquiv K x).transfer_galois.trans
      (orbitField_isGalois_iff_stabilizer_eq_bot x)

/-- `rem:field-examples`: the given field is non-Galois precisely for a nontrivial point stabilizer.
-/
theorem numberField_not_isGalois_iff_stabilizer_ne_bot (x : FieldRoots K) :
    ¬ IsGalois ℚ K ↔ MulAction.stabilizer (FieldGaloisGroup K) x ≠ ⊥ :=
  not_congr (numberField_isGalois_iff_stabilizer_eq_bot K x)

/-- The actual Galois root action is regular exactly for a Galois number field. -/
theorem numberField_isGalois_iff_regular :
    IsGalois ℚ K ↔ IsCancelSMul (FieldGaloisGroup K) (FieldRoots K) := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  constructor
  · intro h x
    exact (numberField_isGalois_iff_stabilizer_eq_bot K x).mp h
  · intro h
    let x := Classical.choice (fieldRoots_nonempty K)
    exact (numberField_isGalois_iff_stabilizer_eq_bot K x).mpr (h x)

end LambertDigits.NumberFields.Examples
