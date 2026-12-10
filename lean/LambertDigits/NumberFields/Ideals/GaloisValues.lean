import LambertDigits.NumberFields.Ideals.FieldContext
import Mathlib.FieldTheory.Normal.Basic
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Agreement with the existing Galois classification

For a Galois number field, a splitting-field automorphism fixing one
embedding fixes every embedding. Thus the only active root-action value
is the degree plus one. The new value-set independence criterion becomes
exactly the criterion in the existing Galois endpoint, without importing
its unrelated analytic application closure.
-/
noncomputable section
open Polynomial
open scoped Classical
namespace LambertDigits.NumberFields.Ideals

/-- Normality makes the image of every embedding the same field.
Consequently an automorphism fixing one embedding fixes every embedding. -/
theorem normal_fixed_embedding_all
    (K L : Type*) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [Normal ℚ K]
    (σ : L ≃ₐ[ℚ] L) (φ ψ : K →ₐ[ℚ] L)
    (hφ : σ.toAlgHom.comp φ = φ) : σ.toAlgHom.comp ψ = ψ := by
  letI : Algebra K L := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  ext x
  have hψ : φ (ψ.restrictNormal K x) = ψ x := ψ.restrictNormal_commutes K x
  change σ (ψ x) = ψ x
  calc
    _ = σ (φ (ψ.restrictNormal K x)) := congrArg σ hψ.symm
    _ = φ (ψ.restrictNormal K x) := DFunLike.congr_fun hφ _
    _ = ψ x := hψ

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- For a Galois field, a positive fixed-root count is the full degree. -/
theorem galois_rootFixedCount_eq_degree (σ : FieldGaloisGroup K)
    (hσ : 0 < rootFixedCount (fieldPolynomial K) σ) :
    rootFixedCount (fieldPolynomial K) σ = Module.finrank ℚ K := by
  rw [field_rootFixedCount_eq_fixedEmbeddings] at hσ ⊢
  obtain ⟨φ, hφ⟩ := (Nat.card_pos_iff.mp hσ).1
  have hall (ψ : K →ₐ[ℚ] FieldSplittingField K) : σ • ψ = ψ := by
    exact normal_fixed_embedding_all K (FieldSplittingField K) σ φ ψ hφ
  let e : {ψ : K →ₐ[ℚ] FieldSplittingField K // σ • ψ = ψ} ≃
      (K →ₐ[ℚ] FieldSplittingField K) :=
    { toFun := Subtype.val
      invFun := fun ψ => ⟨ψ, hall ψ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card (K →ₐ[ℚ] FieldSplittingField K) := Nat.card_congr e
    _ = Nat.card (FieldRoots K) := Nat.card_congr
      (embeddingsEquivRoots K (FieldSplittingField K) (fieldPowerBasis K))
    _ = Module.finrank ℚ K := fieldRoots_card K

/-- Every Galois root-action fixed count is either zero or the whole degree. -/
theorem galois_rootFixedCount_zero_or_degree (σ : FieldGaloisGroup K) :
    rootFixedCount (fieldPolynomial K) σ = 0 ∨
      rootFixedCount (fieldPolynomial K) σ = Module.finrank ℚ K := by
  by_cases h : rootFixedCount (fieldPolynomial K) σ = 0
  · exact Or.inl h
  · exact Or.inr (galois_rootFixedCount_eq_degree K σ (Nat.pos_of_ne_zero h))

/-- for a Galois number field the active value set
is exactly the degree-plus-one singleton used by the existing theorem.
-/
theorem galois_valueSet : valueSet K = {Module.finrank ℚ K + 1} := by
  ext a
  constructor
  · intro ha
    obtain ⟨σ, hσ, rfl⟩ := mem_activeRootValues.mp ha
    rw [galois_rootFixedCount_eq_degree K σ hσ]
    simp [Nat.add_comm]
  · intro ha
    have he : a = Module.finrank ℚ K + 1 := Finset.mem_singleton.mp ha
    subst a
    simpa only [Nat.add_comm] using degree_add_one_mem_valueSet K

/-- The Galois independence criterion agrees with the degree criterion. -/
theorem galois_exists_independent_value_iff (B : ℕ) :
    (∃ a ∈ valueSet K, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (Module.finrank ℚ K + 1) B := by
  rw [galois_valueSet]
  simp

/-- In a Galois field, the binary exceptional condition is precisely that
the degree plus one is a power of two, as in the existing classification. -/
theorem galois_exists_nonbinary_value_iff :
    (∃ a ∈ valueSet K, ¬ ∃ m : ℕ, a = 2 ^ m) ↔
      ¬ ∃ m : ℕ, Module.finrank ℚ K + 1 = 2 ^ m := by
  rw [galois_valueSet]
  simp

#print axioms normal_fixed_embedding_all
#print axioms galois_rootFixedCount_eq_degree
#print axioms galois_valueSet
#print axioms galois_exists_independent_value_iff
end LambertDigits.NumberFields.Ideals
