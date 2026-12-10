import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Finite binomial identities for the resonant proofs

The Bonferroni inequality has the lower-bound sign required for a zero-hit
event. The second identity counts pairs of equal-cardinality subsets by the
size of their union and is the exact second-moment expansion used in Theorem.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem bonferroni_lower (z k : ℕ) :
    (∑ r ∈ range (2 * k), (-1 : ℤ) ^ r * (z.choose r : ℤ)) ≤
      if z = 0 then 1 else 0 := by
  cases k with
  | zero =>
      simp only [Nat.mul_zero, sum_range_zero]
      split_ifs <;> norm_num
  | succ k =>
      cases z with
      | zero =>
          simp [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            sum_range_succ', Nat.choose_zero_succ]
      | succ z =>
          have heq := Int.alternating_sum_range_choose_eq_choose (n := z) (m := 2 * k + 1)
          have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
            simp [pow_add, pow_mul]
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, heq, hneg]
          simp

theorem bonferroni_lower_real (z k : ℕ) :
    (∑ r ∈ range (2 * k), (-1 : ℝ) ^ r * (z.choose r : ℝ)) ≤
      if z = 0 then 1 else 0 := by
  exact_mod_cast bonferroni_lower z k

theorem weighted_bonferroni_lower {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (Z : ι → ℕ) (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ r ∈ range (2 * k), (-1 : ℝ) ^ r *
      (∑ i ∈ s, w i * ((Z i).choose r : ℝ))) ≤
      ∑ i ∈ s, w i * (if Z i = 0 then 1 else 0) := by
  calc
    _ = ∑ i ∈ s, w i *
        (∑ r ∈ range (2 * k), (-1 : ℝ) ^ r * ((Z i).choose r : ℝ)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro r hr
      ring
    _ ≤ _ := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (bonferroni_lower_real (Z i) k) (hw i hi)

theorem choose_sq_expansion (H M : ℕ) :
    H.choose M ^ 2 =
      ∑ t ∈ range (M + 1), M.choose t * (M + t).choose t * H.choose (M + t) := by
  by_cases hMH : M ≤ H
  · have hv : H.choose M =
        ∑ t ∈ range (M + 1), (H - M).choose t * M.choose t := by
      calc
        H.choose M = ((H - M) + M).choose M := by rw [Nat.sub_add_cancel hMH]
        _ = ∑ ij ∈ Finset.antidiagonal M,
            (H - M).choose ij.1 * M.choose ij.2 := Nat.add_choose_eq _ _ _
        _ = ∑ t ∈ range (M + 1), (H - M).choose t * M.choose (M - t) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ = _ := by
          apply sum_congr rfl
          intro t ht
          rw [Nat.choose_symm (mem_range_succ_iff.mp ht)]
    calc
      H.choose M ^ 2 = H.choose M * H.choose M := by ring
      _ = H.choose M *
          (∑ t ∈ range (M + 1), (H - M).choose t * M.choose t) := by rw [← hv]
      _ = ∑ t ∈ range (M + 1),
          H.choose M * ((H - M).choose t * M.choose t) := by rw [mul_sum]
      _ = _ := by
        apply sum_congr rfl
        intro t ht
        have hc := Nat.choose_mul (n := H) (k := M + t) (s := M) (Nat.le_add_right M t)
        simp only [Nat.add_sub_cancel_left] at hc
        rw [Nat.choose_symm_add] at hc
        calc
          H.choose M * ((H - M).choose t * M.choose t) =
              M.choose t * (H.choose M * (H - M).choose t) := by ring
          _ = M.choose t * (H.choose (M + t) * (M + t).choose t) := by rw [← hc]
          _ = _ := by ring
  · have hHM : H < M := Nat.lt_of_not_ge hMH
    rw [Nat.choose_eq_zero_of_lt hHM]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    symm
    apply sum_eq_zero
    intro t ht
    rw [Nat.choose_eq_zero_of_lt (show H < M + t by omega)]
    simp

theorem choose_sq_expansion_real (H M : ℕ) :
    (H.choose M : ℝ) ^ 2 =
      ∑ t ∈ range (M + 1),
        (M.choose t : ℝ) * ((M + t).choose t : ℝ) * (H.choose (M + t) : ℝ) := by
  exact_mod_cast choose_sq_expansion H M

end LambertDigits.Digits.Foundation.Resonant
