import LambertDigits.Thin.SparseFirstEvents
import LambertDigits.Thin.SparseMean
import LambertDigits.Thin.SigmaCRT

/-! # Connecting the first two single-element bounds to the full mean -/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Thin

theorem sparse_initial_shift_probability_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T) (i : ℤ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      0 < sparseInitialPosition b M z w + i ∧ sparseInitialPosition b M z w + i ≤ (X : ℤ)) :
    sparseInitialProbability b M z T (fun N => (a : ℤ) ∣ N + i) ≤
      (if (Nat.gcd a b : ℤ) ∣ i then 1 else 0) *
        (Nat.gcd a b : ℝ) * smallPrimeWeight z a / a +
        (if a ≤ X then (1 : ℝ) / T else 0) := by
  rw [sparseInitialProbability_eq_count]
  dsimp only [sparseInitialSample, sparseInitialPosition]
  have h := sparse_first_shift_divisibility_proportion_le
    (a := a) (b := b) (M := M) (z := z) (T := T) (X := X) ha hM hT i
    (fun m₀ hm t ht => hcoords (m₀, t) (Finset.mem_product.mpr ⟨hm, ht⟩))
  convert h using 1 <;> congr 3 <;> ext w <;> simp

theorem sparse_initial_center_probability_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      0 < sparseInitialPosition b M z w ∧ sparseInitialPosition b M z w ≤ (X : ℤ)) :
    sparseInitialProbability b M z T (fun N => (a : ℤ) ∣ N) ≤
      (if IsZRough z (a / Nat.gcd a b) then 1 else 0) *
        (1 / ((a / Nat.gcd a b : ℕ) : ℝ) + (if a ≤ X then (1 : ℝ) / T else 0)) := by
  rw [sparseInitialProbability_eq_count]
  dsimp only [sparseInitialSample, sparseInitialPosition]
  have h := sparse_first_center_divisibility_proportion_le
    (a := a) (b := b) (M := M) (z := z) (T := T) (X := X) ha hM hT
    (fun m₀ hm t ht => hcoords (m₀, t) (Finset.mem_product.mpr ⟨hm, ht⟩))
  convert h using 1 <;> congr 3 <;> ext w <;> simp

/-- The first single-element bound for the full σ mean conditioned
on N. The reduction uses the proved nonemptiness theorem. -/
theorem sparse_first_shift_probability_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T) (i : ℤ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      0 < sparseInitialPosition b M z w + i ∧ sparseInitialPosition b M z w + i ≤ (X : ℤ)) :
    sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N + i) ≤
      (if (Nat.gcd a b : ℤ) ∣ i then 1 else 0) *
        (Nat.gcd a b : ℝ) * smallPrimeWeight z a / a +
        (if a ≤ X then (1 : ℝ) / T else 0) := by
  rw [sparseProbability_first_only hT (fun w _ => allowedSigma_nonempty hM z _)]
  exact sparse_initial_shift_probability_le ha hM hT i hcoords

/-- The second single-element bound for the full conditional mean. -/
theorem sparse_first_center_probability_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      0 < sparseInitialPosition b M z w ∧ sparseInitialPosition b M z w ≤ (X : ℤ)) :
    sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N) ≤
      (if IsZRough z (a / Nat.gcd a b) then 1 else 0) *
        (1 / ((a / Nat.gcd a b : ℕ) : ℝ) + (if a ≤ X then (1 : ℝ) / T else 0)) := by
  rw [sparseProbability_first_only hT (fun w _ => allowedSigma_nonempty hM z _)]
  exact sparse_initial_center_probability_le ha hM hT hcoords

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sparse_first_shift_probability_le
#print axioms LambertDigits.Thin.sparse_first_center_probability_le
