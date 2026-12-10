import LambertDigits.NumberFields.Ideals.RootValues
import Mathlib.GroupTheory.GroupAction.Hom

/-! # Equivariant root and embedding descriptions

The root action  is identified with the actual
postcomposition action on embeddings. This also supplies a common action
for the intermediate fields used in the moment argument.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace LambertDigits.NumberFields.Ideals

section Generic

variable (K L : Type*) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

/-- Postcomposition by an automorphism is the actual action on embeddings. -/
instance embeddingMulAction : MulAction (L ≃ₐ[ℚ] L) (K →ₐ[ℚ] L) where
  smul σ φ := σ.toAlgHom.comp φ
  one_smul φ := by ext x; rfl
  mul_smul σ τ φ := by ext x; rfl

@[simp] theorem embedding_smul_apply (σ : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L) (x : K) :
    (σ • φ) x = σ (φ x) := rfl

/-- A power basis identifies embeddings with the roots of its minimal
polynomial, by evaluation at the generator. -/
def embeddingsEquivRoots (pb : PowerBasis ℚ K) :
    (K →ₐ[ℚ] L) ≃ (minpoly ℚ pb.gen).rootSet L :=
  pb.liftEquiv.trans <| Equiv.subtypeEquivRight fun x =>
    (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero pb.isIntegral_gen)).symm

@[simp] theorem embeddingsEquivRoots_apply (pb : PowerBasis ℚ K) (φ : K →ₐ[ℚ] L) :
    ((embeddingsEquivRoots K L pb φ : (minpoly ℚ pb.gen).rootSet L) : L) =
      φ pb.gen := rfl

theorem embeddingsEquivRoots_smul (pb : PowerBasis ℚ K)
    (σ : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L) :
    embeddingsEquivRoots K L pb (σ • φ) = σ • embeddingsEquivRoots K L pb φ := by
  apply Subtype.ext
  rfl

/-- fixed embeddings and fixed polynomial roots
have the same cardinality, for the same actual automorphism.
-/
def fixedEmbeddingsEquivRoots (pb : PowerBasis ℚ K) (σ : L ≃ₐ[ℚ] L) :
    {φ : K →ₐ[ℚ] L // σ • φ = φ} ≃
      {x : (minpoly ℚ pb.gen).rootSet L // σ • x = x} :=
  (embeddingsEquivRoots K L pb).subtypeEquiv fun φ => by
    rw [← embeddingsEquivRoots_smul]
    exact (embeddingsEquivRoots K L pb).injective.eq_iff.symm

theorem fixedEmbeddings_card_eq_roots (pb : PowerBasis ℚ K) (σ : L ≃ₐ[ℚ] L) :
    Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} =
      Nat.card {x : (minpoly ℚ pb.gen).rootSet L // σ • x = x} :=
  Nat.card_congr (fixedEmbeddingsEquivRoots K L pb σ)

end Generic

instance polynomialEmbeddingMulAction (K : Type*) [Field K] [Algebra ℚ K] (f : ℚ[X]) :
    MulAction f.Gal (K →ₐ[ℚ] f.SplittingField) where
  smul σ φ := σ.toAlgHom.comp φ
  one_smul φ := by ext x; rfl
  mul_smul σ τ φ := by ext x; rfl

variable (K : Type*) [Field K] [NumberField K]

/-- the chosen splitting-field root count equals
the number of actual embeddings fixed under postcomposition.
-/
theorem field_rootFixedCount_eq_fixedEmbeddings (σ : FieldGaloisGroup K) :
    rootFixedCount (fieldPolynomial K) σ =
      Nat.card {φ : K →ₐ[ℚ] FieldSplittingField K // σ • φ = φ} := by
  exact (fixedEmbeddings_card_eq_roots K (FieldSplittingField K) (fieldPowerBasis K) σ).symm

end LambertDigits.NumberFields.Ideals
