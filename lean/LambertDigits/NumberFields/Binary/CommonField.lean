import LambertDigits.NumberFields.Binary.NormalEmbeddingCounts

/-! # A concrete common Galois field for two number fields

The ambient field is the splitting field of the product of the two
actual primitive minimal polynomials. Both embeddings are constructed
from roots, rather than supplied as hypotheses.
-/

noncomputable section
open Polynomial LambertDigits.NumberFields.Ideals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LambertDigits.NumberFields.Binary

variable (K F : Type*) [Field K] [Field F] [NumberField K] [NumberField F]

/-- The actual common splitting field of the two generating polynomials. -/
abbrev CommonField := ((fieldPolynomial K) * (fieldPolynomial F)).SplittingField

instance commonField_numberField : NumberField (CommonField K F) :=
  NumberField.of_module_finite ℚ (CommonField K F)

instance commonField_isGalois : IsGalois ℚ (CommonField K F) where

theorem commonField_splits_left :
    ((fieldPolynomial K).map (algebraMap ℚ (CommonField K F))).Splits := by
  have h := SplittingField.splits ((fieldPolynomial K) * (fieldPolynomial F))
  rw [Polynomial.map_mul] at h
  have hK : (fieldPolynomial K).map (algebraMap ℚ (CommonField K F)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (fieldPowerBasis K).isIntegral_gen)
  have hF : (fieldPolynomial F).map (algebraMap ℚ (CommonField K F)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (fieldPowerBasis F).isIntegral_gen)
  exact ((splits_mul hK hF).mp h).1

theorem commonField_splits_right :
    ((fieldPolynomial F).map (algebraMap ℚ (CommonField K F))).Splits := by
  have h := SplittingField.splits ((fieldPolynomial K) * (fieldPolynomial F))
  rw [Polynomial.map_mul] at h
  have hK : (fieldPolynomial K).map (algebraMap ℚ (CommonField K F)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (fieldPowerBasis K).isIntegral_gen)
  have hF : (fieldPolynomial F).map (algebraMap ℚ (CommonField K F)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (fieldPowerBasis F).isIntegral_gen)
  exact ((splits_mul hK hF).mp h).2

/-- A split primitive polynomial gives an actual embedding into its target. -/
def embeddingOfPrimitiveSplits (L : Type*) [Field L] [Algebra ℚ L]
    (h : ((fieldPolynomial K).map (algebraMap ℚ L)).Splits) : K →ₐ[ℚ] L := by
  have hc : Fintype.card ((fieldPolynomial K).rootSet L) = Module.finrank ℚ K :=
    (Polynomial.card_rootSet_eq_natDegree
      (Algebra.IsSeparable.isSeparable ℚ (fieldPowerBasis K).gen) h).trans
      (fieldPolynomial_natDegree K)
  have hn : Nonempty ((fieldPolynomial K).rootSet L) :=
    Fintype.card_pos_iff.mp (hc ▸ Module.finrank_pos)
  exact (embeddingsEquivRoots K L (fieldPowerBasis K)).symm (Classical.choice hn)

/-- The original first field is genuinely embedded in the common field. -/
def commonLeftEmbedding : K →ₐ[ℚ] CommonField K F :=
  embeddingOfPrimitiveSplits K (CommonField K F) (commonField_splits_left K F)

/-- The original second field is genuinely embedded in the common field. -/
def commonRightEmbedding : F →ₐ[ℚ] CommonField K F :=
  embeddingOfPrimitiveSplits F (CommonField K F) (commonField_splits_right K F)

/-- The concrete image of the first field. -/
def commonLeftField : IntermediateField ℚ (CommonField K F) :=
  (commonLeftEmbedding K F).fieldRange

/-- The concrete image of the second field. -/
def commonRightField : IntermediateField ℚ (CommonField K F) :=
  (commonRightEmbedding K F).fieldRange

def commonLeftEquiv : K ≃ₐ[ℚ] commonLeftField K F :=
  AlgEquiv.ofInjectiveField (commonLeftEmbedding K F)

def commonRightEquiv : F ≃ₐ[ℚ] commonRightField K F :=
  AlgEquiv.ofInjectiveField (commonRightEmbedding K F)

instance commonLeftField_isGalois [IsGalois ℚ K] : IsGalois ℚ (commonLeftField K F) :=
  IsGalois.of_algEquiv (commonLeftEquiv K F)

instance commonRightField_isGalois [IsGalois ℚ F] : IsGalois ℚ (commonRightField K F) :=
  IsGalois.of_algEquiv (commonRightEquiv K F)

theorem commonLeftField_degree :
    Module.finrank ℚ (commonLeftField K F) = Module.finrank ℚ K :=
  (commonLeftEquiv K F).toLinearEquiv.finrank_eq.symm

theorem commonRightField_degree :
    Module.finrank ℚ (commonRightField K F) = Module.finrank ℚ F :=
  (commonRightEquiv K F).toLinearEquiv.finrank_eq.symm

/-- Containment of the actual image fields would produce an actual
embedding of the second original field into the first. -/
theorem commonRight_not_le_left (h : ¬ Nonempty (F →ₐ[ℚ] K)) :
    ¬ commonRightField K F ≤ commonLeftField K F := by
  intro hle
  let ψ : F →ₐ[ℚ] commonLeftField K F :=
    { toFun := fun x => ⟨commonRightEmbedding K F x, hle ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      commutes' := fun x => Subtype.ext ((commonRightEmbedding K F).commutes x) }
  exact h ⟨(commonLeftEquiv K F).symm.toAlgHom.comp ψ⟩

#print axioms commonLeftEmbedding
#print axioms commonRightEmbedding
#print axioms commonRight_not_le_left
end LambertDigits.NumberFields.Binary
