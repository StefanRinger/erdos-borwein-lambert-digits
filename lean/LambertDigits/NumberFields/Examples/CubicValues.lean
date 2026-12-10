import LambertDigits.NumberFields.Examples.RootPermutations
import LambertDigits.NumberFields.Ideals.FieldContext
import Mathlib.FieldTheory.Galois.Abelian

/-! # The complete root values of a non-Galois cubic field

`rem:field-examples`, the symmetric root action is
derived from the degree and non-Galois hypothesis, and is not an extra
assumption on the example.
-/

noncomputable section
open Finset Polynomial LambertDigits.NumberFields.Ideals
open scoped Classical NumberField

namespace LambertDigits.NumberFields.Examples
variable (K : Type*) [Field K] [NumberField K]

/-- A non-Galois cubic has splitting-field Galois group of order six. -/
theorem nonGalois_cubic_galois_card (hdegree : Module.finrank ℚ K = 3)
    (hNG : ¬ IsGalois ℚ K) : Nat.card (FieldGaloisGroup K) = 6 := by
  have hirr : Irreducible (fieldPolynomial K) :=
    minpoly.irreducible (fieldPowerBasis K).isIntegral_gen
  have hp : (fieldPolynomial K).natDegree.Prime := by
    rw [fieldPolynomial_natDegree, hdegree]
    decide
  have hthree : 3 ∣ Nat.card (FieldGaloisGroup K) := by
    simpa only [fieldPolynomial_natDegree, hdegree] using Gal.prime_degree_dvd_card hirr hp
  have hsix : Nat.card (FieldGaloisGroup K) ∣ 6 := by
    have h := fieldGalois_card_dvd_factorial K hdegree
    rw [show Nat.factorial 3 = 6 by norm_num [Nat.factorial]] at h
    exact h
  have hpos : 0 < Nat.card (FieldGaloisGroup K) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hsix
  obtain ⟨m, hm⟩ := hthree
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with hm1 | hm2
  · have hcard : Nat.card (FieldGaloisGroup K) = 3 := by omega
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hcardAut : Nat.card ((FieldSplittingField K) ≃ₐ[ℚ] (FieldSplittingField K)) = 3 := hcard
    letI : IsCyclic ((FieldSplittingField K) ≃ₐ[ℚ] (FieldSplittingField K)) :=
      isCyclic_of_prime_card hcardAut
    letI : IsAbelianGalois ℚ (FieldSplittingField K) :=
      IsAbelianGalois.of_isCyclic ℚ (FieldSplittingField K)
    have habelian : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom (fieldEmbedding K)
    exact (hNG habelian.toIsGalois).elim
  · omega

/-- `rem:field-examples`: the complete cubic values are exactly
one, two and four, including the inactive derangement value one.
-/
theorem nonGalois_cubic_full_values (hdegree : Module.finrank ℚ K = 3)
    (hNG : ¬ IsGalois ℚ K) : fullValueSet K = {1, 2, 4} := by
  let e := fieldRootNumbering K hdegree
  have hcard : Nat.card (FieldGaloisGroup K) = Nat.factorial 3 := by
    rw [show Nat.factorial 3 = 6 by norm_num [Nat.factorial]]
    exact nonGalois_cubic_galois_card K hdegree hNG
  exact (fullValueSet_eq_permutationValues K e
    (rootPermutation_bijective_of_card K e hcard).2).trans cubic_permutation_values

/-- The cubic active values omit only the derangement value one. -/
theorem nonGalois_cubic_active_values (hdegree : Module.finrank ℚ K = 3)
    (hNG : ¬ IsGalois ℚ K) : valueSet K = {2, 4} := by
  rw [valueSet_eq_fullValueSet_erase_one, nonGalois_cubic_full_values K hdegree hNG]
  decide

/-- `rem:field-examples`: the exact respective cubic group
proportions are one third, one half, and one sixth.
-/
theorem nonGalois_cubic_value_proportions (hdegree : Module.finrank ℚ K = 3)
    (hNG : ¬ IsGalois ℚ K) :
    fieldValueProportion K 1 = (1/3:ℝ) ∧
      fieldValueProportion K 2 = (1/2:ℝ) ∧ fieldValueProportion K 4 = (1/6:ℝ) := by
  let e := fieldRootNumbering K hdegree
  have hcard := nonGalois_cubic_galois_card K hdegree hNG
  have hcard' : Nat.card (FieldGaloisGroup K) = Nat.factorial 3 := by
    rw [show Nat.factorial 3 = 6 by norm_num [Nat.factorial]]
    exact hcard
  have hbij := rootPermutation_bijective_of_card K e hcard'
  have hzero := (field_fixedClass_card_eq K e hbij 0).trans cubic_permutation_counts.1
  have hone := (field_fixedClass_card_eq K e hbij 1).trans cubic_permutation_counts.2.1
  have hthree := (field_fixedClass_card_eq K e hbij 3).trans cubic_permutation_counts.2.2
  have hcount (k : ℕ) :
      Nat.card {σ : FieldGaloisGroup K // 1 + rootFixedCount (fieldPolynomial K) σ = k+1} =
        Nat.card {σ : FieldGaloisGroup K // rootFixedCount (fieldPolynomial K) σ = k} := by
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun σ => by omega))
  have hzero' : Nat.card {σ : FieldGaloisGroup K //
      1 + rootFixedCount (fieldPolynomial K) σ = 1} = 2 := (hcount 0).trans hzero
  have hone' : Nat.card {σ : FieldGaloisGroup K //
      1 + rootFixedCount (fieldPolynomial K) σ = 2} = 3 := (hcount 1).trans hone
  have hthree' : Nat.card {σ : FieldGaloisGroup K //
      1 + rootFixedCount (fieldPolynomial K) σ = 4} = 1 := (hcount 3).trans hthree
  unfold fieldValueProportion
  rw [hzero', hone', hthree', hcard]
  norm_num

end LambertDigits.NumberFields.Examples
