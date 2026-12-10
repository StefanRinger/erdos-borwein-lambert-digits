import LambertDigits.Arithmetic.Model.Exceptions

/-!
# The uniform prime square tail in the model comparison

After comparing an individual residue
class with independent Poisson variables, the error is summed over
primes. This step needs neither prime density nor Mertens: the
established telescoping tail over all natural numbers even gives
prefactor 1 instead of the 2 used in the paper.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

/-- An arbitrary finite set above a real bound. -/
theorem inverse_square_finset_real_tail_le (P : Finset ℕ) {w : ℝ}
    (hw : 1 < w) (hP : ∀ p ∈ P, w < (p : ℝ)) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) := by
  have hf : 0 < ⌊w⌋₊ := (Nat.one_le_floor_iff w).mpr hw.le
  have hsub : P ⊆ Ioc ⌊w⌋₊ (P.sup id) := by
    intro p hp
    refine mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt (by linarith : 0 ≤ w)).mpr (hP p hp)
    · exact Finset.le_sup (f := id) hp
  calc
    _ ≤ ∑ p ∈ Ioc ⌊w⌋₊ (P.sup id), (1 : ℝ) / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ 1 / (⌊w⌋₊ : ℝ) := inverse_square_tail_le hf _
    _ ≤ 1 / (w - 1) := by
      apply one_div_le_one_div_of_le (by linarith : 0 < w - 1)
      have h := Nat.lt_floor_add_one w
      linarith

/-- The sum of all single-prime errors, initially in arbitrary dimension. -/
theorem prime_comparison_square_sum_le (P : Finset ℕ) (R : ℕ) {w : ℝ}
    (hw : 1 < w) (hP : ∀ p ∈ P, w < (p : ℝ)) :
    (∑ p ∈ P, (R : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 / (w - 1) := by
  have h := mul_le_mul_of_nonneg_left (inverse_square_finset_real_tail_le P hw hP)
    (sq_nonneg (R : ℝ))
  simpa only [mul_sum, one_div, div_eq_mul_inv, one_mul] using h

/-- The literal parameters of Lemma, including the empty prime set.
-/
theorem prime_comparison_square_sum_xi (P : Finset ℕ) (R : ℕ) {xi : ℝ}
    (hxi : 2 ≤ xi) (hR : (R : ℝ) ≤ xi ^ 3)
    (hP : ∀ p ∈ P, xi ^ 12 < (p : ℝ)) :
    (∑ p ∈ P, (R : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤ xi ^ 6 / (xi ^ 12 - 1) := by
  have hxi0 : 0 ≤ xi := by linarith
  have hw : 1 < xi ^ 12 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hxi 12
    norm_num at hpow
    linarith
  apply (prime_comparison_square_sum_le P R hw hP).trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  calc
    (R : ℝ) ^ 2 ≤ (xi ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR 2
    _ = xi ^ 6 := by ring

theorem prime_comparison_square_sum_xi_paper (P : Finset ℕ) (R : ℕ) {xi : ℝ}
    (hxi : 2 ≤ xi) (hR : (R : ℝ) ≤ xi ^ 3)
    (hP : ∀ p ∈ P, xi ^ 12 < (p : ℝ)) :
    (∑ p ∈ P, (R : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤ 2 * xi ^ 6 / (xi ^ 12 - 1) := by
  have h := prime_comparison_square_sum_xi P R hxi hR hP
  have hs : 0 ≤ ∑ p ∈ P, (R : ℝ) ^ 2 / (p : ℝ) ^ 2 := by positivity
  have hq : 0 ≤ xi ^ 6 / (xi ^ 12 - 1) := hs.trans h
  calc
    _ ≤ xi ^ 6 / (xi ^ 12 - 1) := h
    _ ≤ 2 * (xi ^ 6 / (xi ^ 12 - 1)) := by linarith
    _ = _ := by ring

#print axioms inverse_square_finset_real_tail_le
#print axioms prime_comparison_square_sum_xi
#print axioms prime_comparison_square_sum_xi_paper

end LambertDigits.Arithmetic.Model
