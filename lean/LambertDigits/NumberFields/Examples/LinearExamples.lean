import LambertDigits.NumberFields.Ideals.OrbitFields
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FixedSubmodule

/-! # Linear binary values and the stabilizer criterion

`rem:field-examples`: a linear automorphism over `F_2` has exactly
`2 ^ dim ker(sigma - 1) - 1` fixed nonzero vectors. For a faithful transitive
Galois action, its actual stabilizer fixed field is Galois exactly when the
stabilizer is trivial. The latter is a statement about a supplied Galois
extension; it asserts no inverse-Galois realization theorem.
-/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Examples
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Linear
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The nonzero fixed vectors are exactly the nonzero elements of `ker(sigma-1)`. -/
def nonzeroFixedVectorEquiv (σ : V ≃ₗ[ZMod 2] V) :
    {v : V // v ≠ 0 ∧ σ v = v} ≃
      {v : LinearMap.ker (σ.toLinearMap - LinearMap.id) // v ≠ 0} where
  toFun v := ⟨⟨v.val, by simpa [LinearMap.mem_ker, sub_eq_zero] using v.property.2⟩,
    fun h => v.property.1 (congrArg Subtype.val h)⟩
  invFun v := ⟨v.val.val, (fun h => v.property (Subtype.ext h)), by
    have hh := v.val.property
    change σ v.val.val - v.val.val = 0 at hh
    exact sub_eq_zero.mp hh⟩
  left_inv v := rfl
  right_inv v := rfl

/-- `rem:field-examples`: the exact value of every binary linear automorphism.
-/
theorem binary_linear_value (σ : V ≃ₗ[ZMod 2] V) :
    Fintype.card {v : V // v ≠ 0 ∧ σ v = v} + 1 =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (σ.toLinearMap - LinearMap.id)) := by
  let W := LinearMap.ker (σ.toLinearMap - LinearMap.id)
  have he := Fintype.card_congr (nonzeroFixedVectorEquiv σ)
  have hc := Fintype.card_subtype_compl (fun v : W => v = 0)
  have hzero : Fintype.card {v : W // v = 0} = 1 := by simp
  rw [hzero] at hc
  have hw : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := W))
  have hp : 0 < Fintype.card W := Fintype.card_pos
  rw [he]
  change Fintype.card {v : W // v ≠ 0} + 1 = 2 ^ Module.finrank (ZMod 2) W
  rw [hc]
  omega

end Linear

section Stabilizer
variable {G X : Type*} [Group G] [MulAction G X]
  [FaithfulSMul G X] [MulAction.IsPretransitive G X]

/-- A normal point stabilizer in a faithful transitive action is trivial. -/
theorem normal_stabilizer_eq_bot (x : X) (hn : (MulAction.stabilizer G x).Normal) :
    MulAction.stabilizer G x = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
  have hc := hn.conj_mem' g hg a
  have he := MulAction.mem_stabilizer_iff.mp hc
  simpa only [mul_smul, smul_inv_smul, one_smul] using congrArg (fun z : X => a • z) he

end Stabilizer

section Galois
variable {F E X : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]
  [MulAction (E ≃ₐ[F] E) X] [FaithfulSMul (E ≃ₐ[F] E) X]
  [MulAction.IsPretransitive (E ≃ₐ[F] E) X]

/-- `rem:field-examples`: the actual orbit field is Galois exactly for a trivial stabilizer.
-/
theorem orbitField_isGalois_iff_stabilizer_eq_bot (x : X) :
    IsGalois F (LambertDigits.NumberFields.Ideals.orbitField (F := F) (E := E) x) ↔
      MulAction.stabilizer (E ≃ₐ[F] E) x = ⊥ := by
  let H := MulAction.stabilizer (E ≃ₐ[F] E) x
  change IsGalois F (IntermediateField.fixedField H) ↔ H = ⊥
  constructor
  · intro h
    letI := h
    have hn : (IntermediateField.fixedField H).fixingSubgroup.Normal := inferInstance
    rw [IntermediateField.fixingSubgroup_fixedField] at hn
    exact normal_stabilizer_eq_bot x hn
  · intro h
    letI : H.Normal := by rw [h]; infer_instance
    infer_instance

/-- `rem:field-examples`: nontrivial point stabilizers are exactly the non-Galois case.
-/
theorem orbitField_not_isGalois_iff_stabilizer_ne_bot (x : X) :
    ¬ IsGalois F (LambertDigits.NumberFields.Ideals.orbitField (F := F) (E := E) x) ↔
      MulAction.stabilizer (E ≃ₐ[F] E) x ≠ ⊥ :=
  not_congr (orbitField_isGalois_iff_stabilizer_eq_bot x)

/-- Regular faithful transitive actions give Galois orbit fields. -/
theorem orbitField_isGalois_of_regular [IsCancelSMul (E ≃ₐ[F] E) X] (x : X) :
    IsGalois F (LambertDigits.NumberFields.Ideals.orbitField (F := F) (E := E) x) :=
  (orbitField_isGalois_iff_stabilizer_eq_bot x).mpr (IsCancelSMul.stabilizer_eq_bot x)

end Galois
end LambertDigits.NumberFields.Examples
