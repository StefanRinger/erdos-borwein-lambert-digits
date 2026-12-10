import LambertDigits.NumberFields.Ideals.OrbitFields
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The actual quadratic field of a real Dirichlet character

A nonprincipal quadratic character cuts out an index-two fixed field
inside its cyclotomic field. This construction needs neither a conductor
classification nor an assumed quadratic reciprocity correspondence.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LambertDigits.NumberFields.Binary

/-- A nontrivial character taking only the values `1` and `-1` has
kernel of index two. -/
theorem signCharacter_kernel_index {G : Type*} [Group G]
    (ψ : G →* ℂˣ) (hsign : ∀ σ, (ψ σ : ℂ) = 1 ∨ (ψ σ : ℂ) = -1)
    (htriv : ∃ σ, (ψ σ : ℂ) ≠ 1) : ψ.ker.index = 2 := by
  rw [Subgroup.index_ker]
  obtain ⟨a, ha⟩ := htriv
  have hminus : (ψ a : ℂ) = -1 := (hsign a).resolve_left ha
  apply (Nat.card_eq_two_iff' (1 : ψ.range)).mpr
  refine ⟨⟨ψ a, ⟨a, rfl⟩⟩, ?_, ?_⟩
  · intro h
    exact ha (congrArg (fun z : ψ.range => (z.val : ℂ)) h)
  · intro y hy
    apply Subtype.ext
    apply Units.ext
    obtain ⟨σ, hσ⟩ := y.property
    have hne : (ψ σ : ℂ) ≠ 1 := by
      intro he
      apply hy
      apply Subtype.ext
      apply Units.ext
      rw [← hσ]
      exact he
    rw [← hσ]
    exact ((hsign σ).resolve_left hne).trans hminus.symm

variable (q : ℕ) [NeZero q]

/-- The cyclotomic field used for the actual character kernel. -/
instance characterCyclotomicNumberField : NumberField (CyclotomicField q ℚ) :=
  IsCyclotomicExtension.numberField {q} ℚ (CyclotomicField q ℚ)

instance characterCyclotomicGalois : IsGalois ℚ (CyclotomicField q ℚ) :=
  IsCyclotomicExtension.isGalois {q} ℚ (CyclotomicField q ℚ)

/-- The standard cyclotomic power isomorphism transports the actual
Dirichlet character to a Galois character. -/
def quadraticCharacterAut (χ : DirichletCharacter ℂ q) :
    (CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ) →* ℂˣ :=
  χ.toUnitHom.comp (IsCyclotomicExtension.autEquivPow
    (CyclotomicField q ℚ) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))).toMonoidHom

/-- The field cut out by the literal kernel of the actual character. -/
def quadraticCharacterField (χ : DirichletCharacter ℂ q) :
    IntermediateField ℚ (CyclotomicField q ℚ) :=
  IntermediateField.fixedField (quadraticCharacterAut q χ).ker

instance quadraticCharacterField_numberField (χ : DirichletCharacter ℂ q) :
    NumberField (quadraticCharacterField q χ) := inferInstance

instance quadraticCharacterField_isGalois (χ : DirichletCharacter ℂ q) :
    IsGalois ℚ (quadraticCharacterField q χ) := by
  change IsGalois ℚ (IntermediateField.fixedField (quadraticCharacterAut q χ).ker)
  infer_instance

/-- Quadratic Dirichlet values give the actual sign-valued Galois character. -/
theorem quadraticCharacterAut_sign (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ) :
    (quadraticCharacterAut q χ σ : ℂ) = 1 ∨
      (quadraticCharacterAut q χ σ : ℂ) = -1 := by
  let e := IsCyclotomicExtension.autEquivPow (CyclotomicField q ℚ)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
  change χ (e σ : ZMod q) = 1 ∨ χ (e σ : ZMod q) = -1
  exact (hχ (e σ)).resolve_left (Units.ne_zero (χ.toUnitHom (e σ)))

/-- Nonprincipality survives the cyclotomic Galois isomorphism. -/
theorem quadraticCharacterAut_nontrivial (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ σ, (quadraticCharacterAut q χ σ : ℂ) ≠ 1 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
  let e := IsCyclotomicExtension.autEquivPow (CyclotomicField q ℚ)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
  refine ⟨e.symm a, ?_⟩
  change χ (e (e.symm a) : ZMod q) ≠ 1
  simpa only [e.apply_symm_apply] using ha

/-- every nonprincipal real quadratic Dirichlet
character has a genuine quadratic number field.
-/
theorem quadraticCharacterField_degree (χ : DirichletCharacter ℂ q)
    (hquad : χ.IsQuadratic) (hnon : χ ≠ 1) :
    Module.finrank ℚ (quadraticCharacterField q χ) = 2 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  change (IntermediateField.fixedField (quadraticCharacterAut q χ).ker).fixingSubgroup.index = 2
  rw [IntermediateField.fixingSubgroup_fixedField]
  exact signCharacter_kernel_index (quadraticCharacterAut q χ)
    (quadraticCharacterAut_sign q χ hquad) (quadraticCharacterAut_nontrivial q χ hnon)

/-- Fixing the constructed field pointwise is exactly lying in the
kernel of the actual cyclotomic character. -/
theorem quadraticCharacterField_fixing_iff (χ : DirichletCharacter ℂ q)
    (σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ) :
    σ ∈ (quadraticCharacterField q χ).fixingSubgroup ↔
      (quadraticCharacterAut q χ σ : ℂ) = 1 := by
  unfold quadraticCharacterField
  rw [IntermediateField.fixingSubgroup_fixedField, MonoidHom.mem_ker]
  exact Units.ext_iff

#print axioms signCharacter_kernel_index
#print axioms quadraticCharacterField_degree
#print axioms quadraticCharacterField_fixing_iff
end LambertDigits.NumberFields.Binary
