import LambertDigits.NumberFields.Examples.RootPermutations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # The three quartic value sets printed
-/

noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical NumberField

namespace LambertDigits.NumberFields.Examples
variable (K : Type*) [Field K] [NumberField K]

/-- `rem:field-examples`, a quartic symmetric
root action has exactly the active values two, three and five.
-/
theorem quartic_S4_values_of_card (hdegree : Module.finrank ℚ K = 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 24) :
    valueSet K = {2, 3, 5} := by
  let e := fieldRootNumbering K hdegree
  have hfull := fullValueSet_eq_permutationValues K e
    (rootPermutation_bijective_of_card K e
      (by simpa only [show (4 : ℕ).factorial = 24 by decide] using hcard)).surjective
  rw [quartic_permutation_values] at hfull
  rw [valueSet_eq_fullValueSet_erase_one, hfull]
  decide

/-- `rem:field-examples`, the faithful quartic
root action of an order-twelve group is the actual alternating subgroup.
-/
theorem quartic_A4_range_of_card (e : FieldRoots K ≃ Fin 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 12) :
    (rootPermutation K e).range = alternatingGroup (Fin 4) := by
  let φ := rootPermutation K e
  have hH : Nat.card φ.range = 12 := by
    exact (Nat.card_congr (Equiv.ofInjective φ (rootPermutation_injective K e))).symm.trans hcard
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  rw [Subgroup.index_eq_card_div, hH, Nat.card_perm, Nat.card_fin]
  decide

/-- `rem:field-examples`, relabelling the
order-twelve root group preserves the complete computed alternating values.
-/
theorem quartic_A4_full_values_of_card (hdegree : Module.finrank ℚ K = 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 12) :
    fullValueSet K = alternatingQuarticValues := by
  let e := fieldRootNumbering K hdegree
  have hrange := quartic_A4_range_of_card K e hcard
  ext v
  rw [fullValueSet, mem_fullRootValues]
  simp only [alternatingQuarticValues, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨rootPermutation K e σ, ?_, ?_⟩
    · have hmem : rootPermutation K e σ ∈ (rootPermutation K e).range := ⟨σ, rfl⟩
      rw [hrange, Equiv.Perm.mem_alternatingGroup] at hmem
      exact hmem
    · rwa [← rootFixedCount_eq_permutationFixedCount K e σ]
  · rintro ⟨τ, hsign, hτ⟩
    have hmem : τ ∈ (rootPermutation K e).range := by
      rw [hrange, Equiv.Perm.mem_alternatingGroup]
      exact hsign
    obtain ⟨σ, hσ⟩ := hmem
    refine ⟨σ, ?_⟩
    rw [rootFixedCount_eq_permutationFixedCount K e σ, hσ]
    exact hτ

/-- `rem:field-examples`, a quartic alternating
root group has exactly the active values two and five.
-/
theorem quartic_A4_values_of_card (hdegree : Module.finrank ℚ K = 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 12) :
    valueSet K = {2, 5} := by
  rw [valueSet_eq_fullValueSet_erase_one,
    quartic_A4_full_values_of_card K hdegree hcard, alternating_quartic_values]
  decide

/-- `rem:field-examples`, each element of an
order-eight quartic root group has zero, two or four fixed roots.
-/
theorem quartic_D4_fixed_counts_of_card (e : FieldRoots K ≃ Fin 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 8) (σ : FieldGaloisGroup K) :
    rootFixedCount (fieldPolynomial K) σ = 0 ∨
    rootFixedCount (fieldPolynomial K) σ = 2 ∨
    rootFixedCount (fieldPolynomial K) σ = 4 := by
  rw [rootFixedCount_eq_permutationFixedCount K e σ]
  apply quartic_eighth_power_fixed_counts
  have hσ : σ ^ 8 = 1 := by simpa only [hcard] using (pow_card_eq_one' (x := σ))
  rw [← map_pow, hσ, map_one]

/-- `rem:field-examples`, pigeonhole forces a
nontrivial element of an order-eight quartic root group to fix two roots.
-/
theorem quartic_D4_exists_two_fixed_of_card (e : FieldRoots K ≃ Fin 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 8) :
    ∃ σ : FieldGaloisGroup K, rootFixedCount (fieldPolynomial K) σ = 2 := by
  have hG : Fintype.card (FieldGaloisGroup K) = 8 := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨σ, τ, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun σ : FieldGaloisGroup K => rootPermutation K e σ (0 : Fin 4))
    (by norm_num [hG] : Fintype.card (Fin 4) < Fintype.card (FieldGaloisGroup K))
  let δ := τ⁻¹ * σ
  have hδ : δ ≠ 1 := by
    intro h
    exact hne ((inv_mul_eq_one.mp h).symm)
  have hfix : rootPermutation K e δ (0 : Fin 4) = 0 := by
    dsimp only [δ]
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, heq]
    exact Equiv.symm_apply_apply _ _
  have hpos : 0 < permutationFixedCount (rootPermutation K e δ) := by
    unfold permutationFixedCount
    exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩
  have hfour : rootFixedCount (fieldPolynomial K) δ ≠ 4 := by
    intro h
    rw [rootFixedCount_eq_permutationFixedCount K e δ] at h
    have hp := (quartic_all_fixed_iff _).mp h
    exact hδ (rootPermutation_injective K e (by simpa only [map_one] using hp))
  rcases quartic_D4_fixed_counts_of_card K e hcard δ with hzero | htwo | hfour'
  · rw [← rootFixedCount_eq_permutationFixedCount K e δ, hzero] at hpos
    omega
  · exact ⟨δ, htwo⟩
  · exact (hfour hfour').elim

/-- `rem:field-examples`, a quartic order-eight
root group has exactly the active values three and five.
-/
theorem quartic_D4_values_of_card (hdegree : Module.finrank ℚ K = 4)
    (hcard : Nat.card (FieldGaloisGroup K) = 8) :
    valueSet K = {3, 5} := by
  let e := fieldRootNumbering K hdegree
  obtain ⟨σ, hσ⟩ := quartic_D4_exists_two_fixed_of_card K e hcard
  have hthree : 3 ∈ valueSet K :=
    mem_activeRootValues.mpr ⟨σ, by omega, by omega⟩
  have hfive : 5 ∈ valueSet K := by
    simpa only [hdegree, Nat.reduceAdd] using degree_add_one_mem_valueSet K
  ext v
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    obtain ⟨τ, hτpos, hτ⟩ := mem_activeRootValues.mp hv
    rcases quartic_D4_fixed_counts_of_card K e hcard τ with hz | ht | hf <;> omega
  · rintro (rfl | rfl) <;> assumption

/-- `rem:field-examples`: the printed `A4` hypothesis directly
implies the exact two-element active set.
-/
theorem quartic_A4_values (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* alternatingGroup (Fin 4)) :
    valueSet K = {2, 5} := by
  apply quartic_A4_values_of_card K hdegree
  apply (Nat.card_congr e.toEquiv).trans
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

/-- `rem:field-examples`: the printed `D4` hypothesis directly
implies the exact two-element active set.
-/
theorem quartic_D4_values (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* DihedralGroup 4) :
    valueSet K = {3, 5} := by
  apply quartic_D4_values_of_card K hdegree
  apply (Nat.card_congr e.toEquiv).trans
  rw [DihedralGroup.nat_card]

/-- `rem:field-examples`: the printed `` hypothesis directly
implies the exact three-element active set.
-/
theorem quartic_S4_values (hdegree : Module.finrank ℚ K = 4)
    (e : FieldGaloisGroup K ≃* Equiv.Perm (Fin 4)) :
    valueSet K = {2, 3, 5} := by
  apply quartic_S4_values_of_card K hdegree
  apply (Nat.card_congr e.toEquiv).trans
  rw [Nat.card_perm, Nat.card_fin]
  decide

#print axioms quartic_S4_values_of_card
#print axioms quartic_A4_range_of_card
#print axioms quartic_A4_full_values_of_card
#print axioms quartic_A4_values_of_card
#print axioms quartic_D4_fixed_counts_of_card
#print axioms quartic_D4_exists_two_fixed_of_card
#print axioms quartic_D4_values_of_card
#print axioms quartic_A4_values
#print axioms quartic_D4_values
#print axioms quartic_S4_values

end LambertDigits.NumberFields.Examples
