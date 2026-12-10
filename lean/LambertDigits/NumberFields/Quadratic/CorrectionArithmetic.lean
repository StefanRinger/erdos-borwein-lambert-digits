import LambertDigits.NumberFields.Quadratic.CorrectionEuler
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Bounded prefix means for the character divisor correction

The finite convolution sum is regrouped by its first factor. The inner
character sum is always zero or one, by its literal four-periodic values.
This proves the manuscript's bound without an analytic summability premise.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

theorem chi4AF_prefix_eq (N : ℕ) :
    (∑ n ∈ Ioc 0 N, chi4AF n) =
      if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N), ih, chi4AF_apply,
      ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega

theorem chi4AF_prefix_nonneg (N : ℕ) : 0 ≤ ∑ n ∈ Ioc 0 N, chi4AF n := by
  rw [chi4AF_prefix_eq]
  split_ifs <;> norm_num

theorem chi4AF_prefix_le_one (N : ℕ) : (∑ n ∈ Ioc 0 N, chi4AF n) ≤ 1 := by
  rw [chi4AF_prefix_eq]
  split_ifs <;> norm_num

theorem h_prefix_Ioc_le (N : ℕ) : (∑ n ∈ Ioc 0 N, h n) ≤ (N : ℤ) := by
  unfold h
  rw [mul_comm chi4AF, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℤ) := by
      apply sum_le_sum
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
      have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = 1 := by
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn0]
      rw [hz, one_mul]
      exact chi4AF_prefix_le_one _
    _ = (N : ℤ) := by simp

theorem h_prefix_le (N : ℕ) : (∑ n ∈ Icc 1 N, h n) ≤ (N : ℤ) := by
  rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc 0 N]
  exact h_prefix_Ioc_le N

theorem h_prefix_nonneg (N : ℕ) : 0 ≤ ∑ n ∈ Icc 1 N, h n :=
  sum_nonneg fun n _ => h_nonneg n

theorem h_prefix_bounds (N : ℕ) :
    0 ≤ ∑ n ∈ Icc 1 N, h n ∧ (∑ n ∈ Icc 1 N, h n) ≤ (N : ℤ) :=
  ⟨h_prefix_nonneg N, h_prefix_le N⟩

theorem h_abs_prefix_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, |(h n : ℝ)|) ≤ (N : ℝ) := by
  have heq : (∑ n ∈ Icc 1 N, |(h n : ℝ)|) =
      ((∑ n ∈ Icc 1 N, h n : ℤ) : ℝ) := by
    push_cast
    apply sum_congr rfl
    intro n _
    exact abs_of_nonneg (by exact_mod_cast h_nonneg n)
  rw [heq]
  exact_mod_cast h_prefix_le N

theorem hOdd_nonneg (n : ℕ) : 0 ≤ hOdd n := by
  unfold hOdd
  split_ifs
  · exact h_nonneg n
  · rfl

theorem hEven_nonneg (n : ℕ) : 0 ≤ hEven n := by
  unfold hEven
  split_ifs
  · exact h_nonneg n
  · rfl

theorem hOdd_le_h (n : ℕ) : hOdd n ≤ h n := by
  unfold hOdd
  split_ifs
  · rfl
  · exact h_nonneg n

theorem hEven_le_h (n : ℕ) : hEven n ≤ h n := by
  unfold hEven
  split_ifs
  · rfl
  · exact h_nonneg n

theorem hOdd_prefix_bounds (N : ℕ) :
    0 ≤ ∑ n ∈ Icc 1 N, hOdd n ∧ (∑ n ∈ Icc 1 N, hOdd n) ≤ (N : ℤ) := by
  constructor
  · exact sum_nonneg fun n _ => hOdd_nonneg n
  · exact (sum_le_sum fun n _ => hOdd_le_h n).trans (h_prefix_le N)

theorem hEven_prefix_bounds (N : ℕ) :
    0 ≤ ∑ n ∈ Icc 1 N, hEven n ∧ (∑ n ∈ Icc 1 N, hEven n) ≤ (N : ℤ) := by
  constructor
  · exact sum_nonneg fun n _ => hEven_nonneg n
  · exact (sum_le_sum fun n _ => hEven_le_h n).trans (h_prefix_le N)

theorem hOdd_abs_prefix_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, |(hOdd n : ℝ)|) ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |(h n : ℝ)| := by
      apply sum_le_sum
      intro n _
      rw [abs_of_nonneg (by exact_mod_cast hOdd_nonneg n),
        abs_of_nonneg (by exact_mod_cast h_nonneg n)]
      exact_mod_cast hOdd_le_h n
    _ ≤ _ := h_abs_prefix_le N

theorem hEven_abs_prefix_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, |(hEven n : ℝ)|) ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |(h n : ℝ)| := by
      apply sum_le_sum
      intro n _
      rw [abs_of_nonneg (by exact_mod_cast hEven_nonneg n),
        abs_of_nonneg (by exact_mod_cast h_nonneg n)]
      exact_mod_cast hEven_le_h n
    _ ≤ _ := h_abs_prefix_le N

/-- The manuscript's real-cutoff prefix bound, with the positive integer
indices represented exactly by `Icc 1 floor(X)`. -/
theorem h_real_prefix_bounds {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (h n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (h n : ℝ)) ≤ X := by
  constructor
  · exact sum_nonneg fun n _ => by exact_mod_cast h_nonneg n
  · have hh : (∑ n ∈ Icc 1 ⌊X⌋₊, (h n : ℝ)) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast h_prefix_le ⌊X⌋₊
    exact hh.trans (Nat.floor_le hX)

theorem hOdd_real_prefix_bounds {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (hOdd n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (hOdd n : ℝ)) ≤ X := by
  constructor
  · exact sum_nonneg fun n _ => by exact_mod_cast hOdd_nonneg n
  · have hh : (∑ n ∈ Icc 1 ⌊X⌋₊, (hOdd n : ℝ)) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (hOdd_prefix_bounds ⌊X⌋₊).2
    exact hh.trans (Nat.floor_le hX)

theorem hEven_real_prefix_bounds {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (hEven n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (hEven n : ℝ)) ≤ X := by
  constructor
  · exact sum_nonneg fun n _ => by exact_mod_cast hEven_nonneg n
  · have hh : (∑ n ∈ Icc 1 ⌊X⌋₊, (hEven n : ℝ)) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (hEven_prefix_bounds ⌊X⌋₊).2
    exact hh.trans (Nat.floor_le hX)

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.h_prefix_bounds
#print axioms LambertDigits.NumberFields.Quadratic.h_abs_prefix_le
#print axioms LambertDigits.NumberFields.Quadratic.hOdd_abs_prefix_le
#print axioms LambertDigits.NumberFields.Quadratic.hEven_abs_prefix_le
#print axioms LambertDigits.NumberFields.Quadratic.h_real_prefix_bounds
#print axioms LambertDigits.NumberFields.Quadratic.hOdd_real_prefix_bounds
#print axioms LambertDigits.NumberFields.Quadratic.hEven_real_prefix_bounds
