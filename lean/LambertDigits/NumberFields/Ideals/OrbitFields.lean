import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The number fields attached to finite Galois orbits

The cosets of a subgroup are the actual embeddings of its fixed field.
This explicit equivariant correspondence is the algebraic input for the
moment proof of the fixed-point density.
-/

noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Ideals

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Normal F E]

/-- restriction to the actual subgroup fixed field.
-/
def restrictFixed (H : Subgroup (E ≃ₐ[F] E)) (σ : E ≃ₐ[F] E) :
    IntermediateField.fixedField H →ₐ[F] E :=
  σ.toAlgHom.comp (IntermediateField.fixedField H).val

/-- equal restrictions are exactly equal left cosets.
-/
theorem restrictFixed_eq_iff (H : Subgroup (E ≃ₐ[F] E)) (σ τ : E ≃ₐ[F] E) :
    restrictFixed H σ = restrictFixed H τ ↔ σ⁻¹ * τ ∈ H := by
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have he : σ x = τ x := DFunLike.congr_fun h ⟨x, hx⟩
    change σ.symm (τ x) = x
    rw [← he, σ.symm_apply_apply]
  · intro h
    ext x
    change σ (x : E) = τ (x : E)
    have he := h x x.property
    change σ.symm (τ x) = x at he
    have hf := congrArg σ he
    simpa only [AlgEquiv.apply_symm_apply] using hf.symm

/-- the well-defined coset restriction map.
-/
def quotientFixedMap (H : Subgroup (E ≃ₐ[F] E)) :
    (E ≃ₐ[F] E) ⧸ H → (IntermediateField.fixedField H →ₐ[F] E) :=
  Quotient.lift (restrictFixed H) (fun σ τ h =>
    (restrictFixed_eq_iff H σ τ).mpr (QuotientGroup.leftRel_apply.mp h))

@[simp] theorem quotientFixedMap_mk (H : Subgroup (E ≃ₐ[F] E)) (σ : E ≃ₐ[F] E) :
    quotientFixedMap H (QuotientGroup.mk σ) = restrictFixed H σ := rfl

/-- no two distinct cosets have the same embedding.
-/
theorem quotientFixedMap_injective (H : Subgroup (E ≃ₐ[F] E)) :
    Function.Injective (quotientFixedMap H) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h σ =>
    induction y using Quotient.inductionOn with
    | h τ =>
      intro h
      exact QuotientGroup.eq.mpr ((restrictFixed_eq_iff H σ τ).mp h)

/-- every embedding of a fixed field extends to
an automorphism of the finite normal ambient field.
-/
theorem quotientFixedMap_surjective (H : Subgroup (E ≃ₐ[F] E)) :
    Function.Surjective (quotientFixedMap H) := by
  intro φ
  let σ : E ≃ₐ[F] E := AlgEquiv.ofBijective (φ.liftNormal E)
    (AlgHom.normal_bijective F E E _)
  refine ⟨QuotientGroup.mk σ, ?_⟩
  ext x
  exact φ.liftNormal_commutes E x

/-- the actual coset/embedding equivalence.
-/
def quotientFixedEquiv (H : Subgroup (E ≃ₐ[F] E)) :
    (E ≃ₐ[F] E) ⧸ H ≃ (IntermediateField.fixedField H →ₐ[F] E) :=
  Equiv.ofBijective (quotientFixedMap H)
    ⟨quotientFixedMap_injective H, quotientFixedMap_surjective H⟩

/-- the equivalence intertwines the actual Galois
action with composition on the target of an embedding.
-/
theorem quotientFixedEquiv_smul (H : Subgroup (E ≃ₐ[F] E))
    (σ : E ≃ₐ[F] E) (x : (E ≃ₐ[F] E) ⧸ H) :
    quotientFixedEquiv H (σ • x) = σ.toAlgHom.comp (quotientFixedEquiv H x) := by
  induction x using Quotient.inductionOn with
  | h τ => rfl

/-- the intermediate field attached to a Galois
orbit is the actual fixed field of its point stabilizer.
-/
def orbitField {X : Type*} [MulAction (E ≃ₐ[F] E) X] (x : X) :
    IntermediateField F E :=
  IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[F] E) x)

/-- each actual orbit is the embedding set of its
stabilizer fixed field. No assumed permutation character enters here.
-/
def orbitFieldEquiv {X : Type*} [MulAction (E ≃ₐ[F] E) X] (x : X) :
    MulAction.orbit (E ≃ₐ[F] E) x ≃ (orbitField (F := F) (E := E) x →ₐ[F] E) :=
  (MulAction.orbitEquivQuotientStabilizer (E ≃ₐ[F] E) x).trans
    (quotientFixedEquiv _)

#print axioms quotientFixedEquiv
#print axioms orbitFieldEquiv
end LambertDigits.NumberFields.Ideals
