import LambertDigits.NumberFields.Ideals.Embeddings
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Normal.Basic

/-! # Reduction of number-field embeddings to integral residue homomorphisms

For correction  the ring of integers is used as a whole. Its finite
free rank bounds the number of homomorphisms into every residue field.
Consequently injectivity of reduction already gives surjectivity; no
monogenic order or order-index restriction is required.
-/

noncomputable section
open NumberField
open scoped NumberField Classical
universe u v w

namespace LambertDigits.NumberFields.Ideals

variable (K : Type u) (L : Type v) [Field K] [Field L]
  [NumberField K] [NumberField L]

/-- A normal ambient field containing `K` contains all rational embeddings of `K`. -/
theorem numberField_embeddings_card [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L] :
    Nat.card (K →ₐ[ℚ] L) = Module.finrank ℚ K := by
  let B := fieldPowerBasis K
  have hs : ((minpoly ℚ B.gen).map (algebraMap ℚ L)).Splits := by
    have h := (inferInstance : Normal ℚ L).splits (algebraMap K L B.gen)
    rw [minpoly.algebraMap_eq (algebraMap K L).injective] at h
    exact h
  exact (AlgHom.natCard_of_powerBasis B
    (Algebra.IsSeparable.isSeparable ℚ B.gen) hs).trans B.finrank.symm

variable (F : Type w) [CommRing F] [IsDomain F]

/-- The actual integral homomorphism set has cardinality at most the field degree. -/
theorem integerHom_card_le_degree :
    Nat.card (𝓞 K →ₐ[ℤ] F) ≤ Module.finrank ℚ K := by
  exact (card_algHom_le_finrank ℤ (𝓞 K) F).trans_eq (RingOfIntegers.rank K)

variable {K L F}

/-- Reduce the actual restriction of a rational embedding to the ring of integers. -/
def reduceEmbedding (ρ : 𝓞 L →ₐ[ℤ] F) (φ : K →ₐ[ℚ] L) : 𝓞 K →ₐ[ℤ] F :=
  ρ.comp ((φ.restrictScalars ℤ).mapIntegralClosure)

@[simp] theorem reduceEmbedding_apply (ρ : 𝓞 L →ₐ[ℤ] F)
    (φ : K →ₐ[ℚ] L) (x : 𝓞 K) :
    reduceEmbedding ρ φ x = ρ ((φ.restrictScalars ℤ).mapIntegralClosure x) := rfl

/-- Once reductions are distinct, the finite-free rank bound supplies every residue homomorphism. -/
theorem reduceEmbedding_bijective_of_injective (ρ : 𝓞 L →ₐ[ℤ] F)
    (hcard : Nat.card (K →ₐ[ℚ] L) = Module.finrank ℚ K)
    (hinj : Function.Injective (reduceEmbedding (K := K) ρ)) :
    Function.Bijective (reduceEmbedding (K := K) ρ) := by
  apply hinj.bijective_of_nat_card_le
  exact (integerHom_card_le_degree K F).trans_eq hcard.symm

/-- The reduction bijection for a normal ambient field, from its proved injectivity. -/
def embeddingsReductionEquiv [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L]
    (ρ : 𝓞 L →ₐ[ℤ] F)
    (hinj : Function.Injective (reduceEmbedding (K := K) ρ)) :
    (K →ₐ[ℚ] L) ≃ (𝓞 K →ₐ[ℤ] F) :=
  Equiv.ofBijective (reduceEmbedding ρ)
    (reduceEmbedding_bijective_of_injective ρ (numberField_embeddings_card K L) hinj)

end LambertDigits.NumberFields.Ideals
