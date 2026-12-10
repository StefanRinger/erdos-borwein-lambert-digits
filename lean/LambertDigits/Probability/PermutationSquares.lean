import LambertDigits.Probability.PermutationPrefix
import LambertDigits.Probability.DisjointLists
import LambertDigits.Probability.ProjectionFiltration

/-!
# Conditional square mass of the permutation source

The squares are computed from the actual prefix probabilities.
For disjoint equally sized target lists, the result is the harmonic sum.
-/

noncomputable section
set_option maxHeartbeats 200000
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

theorem permutation_list_rate {q J : ℕ} (A : Fin q → Fin q → targetList J)
    (i : Fin q) (x : Fin q → Fin q) (hx : (permutationLaw q).mass x ≠ 0)
    (a : Fin J) :
    conditionalExpectation (permutationLaw q).mass i.val
      (fun y => if a ∈ A i (y i) then 1 else 0) x =
    ∑ z, if a ∈ A i z then
      (if z ∈ permutationRead i.val x then 0 else 1 / ((q - i.val : ℕ) : ℝ))
      else 0 := by
  rw [conditional_expectation_row (permutationReference q) i
    (fun _ z => if a ∈ A i z then (1 : ℝ) else 0)
    (fun z => predictable.constant i.val _)
    (prefix_mass_pos (permutationLaw q).nonneg i.val hx).ne']
  apply sum_congr rfl
  intro z _
  rw [permutation_conditional_row i x hx z]
  split_ifs <;> simp_all

/-- At site i, the sum of conditional hit squares is exactly m/(q-i). -/
theorem permutation_list_squares {q J : ℕ} (m : ℕ)
    (A : Fin q → Fin q → targetList J)
    (hcard : ∀ i z, (A i z).card = m)
    (hdisj : ∀ i z z', z ≠ z' → Disjoint (A i z) (A i z'))
    (i : Fin q) (x : Fin q → Fin q) (hx : (permutationLaw q).mass x ≠ 0) :
    (∑ a, (conditionalExpectation (permutationLaw q).mass i.val
      (fun y => if a ∈ A i (y i) then 1 else 0) x) ^ 2) =
      (m : ℝ) / ((q - i.val : ℕ) : ℝ) := by
  simp_rw [permutation_list_rate A i x hx]
  trans ∑ z : Fin q, ((A i z).card : ℝ) *
    (if z ∈ permutationRead i.val x then (0 : ℝ)
      else 1 / ((q - i.val : ℕ) : ℝ)) ^ 2
  · convert disjoint_lists_square_sum (A i)
      (fun z => if z ∈ permutationRead i.val x then 0
        else 1 / ((q - i.val : ℕ) : ℝ)) (hdisj i) using 1
    apply sum_congr rfl
    intro a _
    congr 1
    apply sum_congr rfl
    intro z _
    split_ifs <;> rfl
  simp_rw [hcard]
  rw [← mul_sum]
  let T : Finset (Fin q) := univ \ permutationRead i.val x
  have hT : T.card = q - i.val := by
    dsimp only [T]
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin,
      permutation_read_card i.isLt x
        ((permutation_law_ne_zero_iff q x).mp hx).injective]
  have hsum : (∑ z : Fin q,
      (if z ∈ permutationRead i.val x then (0 : ℝ)
        else 1 / ((q - i.val : ℕ) : ℝ)) ^ 2) =
      (T.card : ℝ) * (1 / ((q - i.val : ℕ) : ℝ)) ^ 2 := by
    calc
      _ = ∑ z : Fin q, if z ∈ T then
          (1 / ((q - i.val : ℕ) : ℝ)) ^ 2 else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases hz : z ∈ permutationRead i.val x
        · simp [T, hz]
        · simp [T, hz]
      _ = ∑ z ∈ T, (1 / ((q - i.val : ℕ) : ℝ)) ^ 2 := by
        rw [← sum_filter]
        simp
      _ = _ := by simp
  rw [hsum, hT]
  have hd : ((q - i.val : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt i.isLt).ne'
  field_simp

/-- Exact S₂ for a uniform permutation source and sitewise disjoint m-lists. -/
theorem permutation_raw_s2 {q J : ℕ} (m : ℕ)
    (A : Fin q → Fin q → targetList J)
    (hcard : ∀ i z, (A i z).card = m)
    (hdisj : ∀ i z z', z ≠ z' → Disjoint (A i z) (A i z')) :
    rawS2 (permutationLaw q).mass A =
      (m : ℝ) * ∑ i : Fin q, 1 / ((q - i.val : ℕ) : ℝ) := by
  unfold rawS2
  rw [sum_comm]
  calc
    _ = ∑ i : Fin q, expectation (permutationLaw q).mass (fun x =>
        ∑ a, (conditionalExpectation (permutationLaw q).mass i.val
          (fun y => if a ∈ A i (y i) then 1 else 0) x) ^ 2) := by
      apply sum_congr rfl
      intro i _
      rw [expectation_sum]
    _ = ∑ i : Fin q, expectation (permutationLaw q).mass
        (fun _ => (m : ℝ) / ((q - i.val : ℕ) : ℝ)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro x _
      by_cases hx : (permutationLaw q).mass x = 0
      · simp [hx]
      · dsimp only
        rw [permutation_list_squares m A hcard hdisj i x hx]
    _ = ∑ i : Fin q, (m : ℝ) / ((q - i.val : ℕ) : ℝ) := by simp
    _ = _ := by simp only [mul_sum, mul_one_div]

#print axioms permutation_list_squares
#print axioms permutation_raw_s2
end LambertDigits.Probability
