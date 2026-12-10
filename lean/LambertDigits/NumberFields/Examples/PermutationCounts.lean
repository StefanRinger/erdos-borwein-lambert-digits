import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Finset.Card

/-! # The finite permutation calculations in the field examples

`rem:field-examples`, every finite calculation is
checked by the kernel on the complete group, without native evaluation.
-/

open Finset
namespace LambertDigits.NumberFields.Examples

/-- The literal number of fixed letters of a finite permutation. -/
def permutationFixedCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i => σ i = i)).card

/-- The complete set of values, including the inactive value one. -/
def permutationValues (n : ℕ) : Finset ℕ :=
  univ.image (fun σ : Equiv.Perm (Fin n) => 1 + permutationFixedCount σ)

/-- The values of the actual alternating subgroup in its degree-four action. -/
def alternatingQuarticValues : Finset ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).image
    (fun σ => 1 + permutationFixedCount σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cubic_permutation_values : permutationValues 3 = {1, 2, 4} := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cubic_permutation_counts :
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => permutationFixedCount σ = 0)).card = 2 ∧
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => permutationFixedCount σ = 1)).card = 3 ∧
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => permutationFixedCount σ = 3)).card = 1 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quartic_permutation_values : permutationValues 4 = {1, 2, 3, 5} := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem alternating_quartic_values : alternatingQuarticValues = {1, 2, 5} := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quartic_eighth_power_fixed_counts (σ : Equiv.Perm (Fin 4))
    (hσ : σ^8 = 1) :
    permutationFixedCount σ = 0 ∨ permutationFixedCount σ = 2 ∨
      permutationFixedCount σ = 4 := by
  have h : ∀ τ : Equiv.Perm (Fin 4), τ^8 = 1 →
      permutationFixedCount τ = 0 ∨ permutationFixedCount τ = 2 ∨
        permutationFixedCount τ = 4 := by decide
  exact h σ hσ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quartic_all_fixed_iff (σ : Equiv.Perm (Fin 4)) :
    permutationFixedCount σ = 4 ↔ σ = 1 := by
  have h : ∀ τ : Equiv.Perm (Fin 4), permutationFixedCount τ = 4 ↔ τ = 1 := by decide
  exact h σ

#print axioms cubic_permutation_values
#print axioms cubic_permutation_counts
#print axioms quartic_permutation_values
#print axioms alternating_quartic_values
#print axioms quartic_eighth_power_fixed_counts
#print axioms quartic_all_fixed_iff

end LambertDigits.NumberFields.Examples
