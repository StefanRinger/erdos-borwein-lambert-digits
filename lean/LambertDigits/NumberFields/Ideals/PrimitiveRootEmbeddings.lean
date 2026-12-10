import LambertDigits.NumberFields.Ideals.IntegralRoots
import LambertDigits.NumberFields.Ideals.SeparableReduction

/-! # The integral primitive polynomial and actual embeddings

this adapter permits any integral primitive
element and any normal ambient field, retaining the same automorphism.
-/

noncomputable section
open Polynomial NumberField
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]

theorem integralPrimitive_minpoly_map (θ : 𝓞 K) (pb : PowerBasis ℚ K)
    (hgen : pb.gen = (θ : K)) :
    (minpoly ℤ θ).map (algebraMap ℤ ℚ) = minpoly ℚ pb.gen := by
  rw [hgen]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral).symm

/-- Evaluation at an integral primitive element gives every integral
minimal-polynomial root in the ambient field. -/
def integralPrimitiveEmbeddingsEquivRoots (θ : 𝓞 K) (pb : PowerBasis ℚ K)
    (hgen : pb.gen = (θ : K)) :
    (K →ₐ[ℚ] L) ≃ (minpoly ℤ θ).rootSet L :=
  (embeddingsEquivRoots K L pb).trans <| Set.equivOfEq <| by
    rw [← integralPrimitive_minpoly_map K θ pb hgen, Polynomial.rootSet_map]

@[simp] theorem integralPrimitiveEmbeddingsEquivRoots_apply
    (θ : 𝓞 K) (pb : PowerBasis ℚ K) (hgen : pb.gen = (θ : K)) (φ : K →ₐ[ℚ] L) :
    (integralPrimitiveEmbeddingsEquivRoots K L θ pb hgen φ : L) = φ pb.gen := rfl

theorem integralPrimitiveEmbeddingsEquivRoots_smul
    (θ : 𝓞 K) (pb : PowerBasis ℚ K) (hgen : pb.gen = (θ : K))
    (σ : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L) :
    integralPrimitiveEmbeddingsEquivRoots K L θ pb hgen (σ • φ) =
      σ • integralPrimitiveEmbeddingsEquivRoots K L θ pb hgen φ := by
  apply Subtype.ext
  rfl

def fixedEmbeddingsEquivIntegralPrimitiveRoots
    (θ : 𝓞 K) (pb : PowerBasis ℚ K) (hgen : pb.gen = (θ : K)) (σ : L ≃ₐ[ℚ] L) :
    {φ : K →ₐ[ℚ] L // σ • φ = φ} ≃
      {x : (minpoly ℤ θ).rootSet L // σ • x = x} :=
  (integralPrimitiveEmbeddingsEquivRoots K L θ pb hgen).subtypeEquiv fun φ => by
    rw [← integralPrimitiveEmbeddingsEquivRoots_smul]
    exact (integralPrimitiveEmbeddingsEquivRoots K L θ pb hgen).injective.eq_iff.symm

theorem integral_minpoly_map_separable (θ : 𝓞 K) :
    ((minpoly ℤ θ).map (Int.castRingHom ℚ)).Separable := by
  rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral]
  exact Algebra.IsSeparable.isSeparable ℚ (θ : K)

variable [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L]

theorem integral_minpoly_splits (θ : 𝓞 K) :
    ((minpoly ℤ θ).map (algebraMap ℤ L)).Splits := by
  have h := (inferInstance : Normal ℚ L).splits (algebraMap K L (θ : K))
  rw [minpoly.algebraMap_eq (algebraMap K L).injective,
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ L] at h
  exact h

theorem integral_minpoly_splits_in_integers (θ : 𝓞 K) :
    ((minpoly ℤ θ).map (algebraMap ℤ (𝓞 L))).Splits :=
  splits_in_ringOfIntegers L _ (minpoly.monic θ.isIntegral) (integral_minpoly_splits K L θ)

end LambertDigits.NumberFields.Ideals
