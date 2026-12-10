import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A rational enclosure of the common Poisson factor

The two decimal numbers are rational definitions. Their relation to
`Real.exp (-1)` is derived here from the Taylor series; no external
numerical calculation is a hypothesis of the theorems.
-/

open Finset

namespace LambertDigits.Certificates

def expNegOneLower : ℚ := 367879441171442321595523 / 10 ^ 24

def expNegOneUpper : ℚ := 367879441171442321595524 / 10 ^ 24

theorem expNegOneLower_pos : (0 : ℚ) < expNegOneLower := by
  norm_num [expNegOneLower]

theorem expNegOneUpper_pos : (0 : ℚ) < expNegOneUpper := by
  norm_num [expNegOneUpper]

theorem expNegOneLower_le : (expNegOneLower : ℝ) ≤ Real.exp (-1) := by
  have hupper := Real.exp_bound' (x := (1 : ℝ)) (by norm_num)
    (by norm_num) (n := 33) (by decide)
  have hp : (0 : ℝ) < (expNegOneLower : ℝ) := by
    exact_mod_cast expNegOneLower_pos
  have hnum : (expNegOneLower : ℝ) *
      ((∑ n ∈ range 33, (1 : ℝ) ^ n / (n.factorial : ℝ)) +
        (1 : ℝ) ^ 33 * (33 + 1) / ((33 : ℕ).factorial * 33)) ≤ 1 := by
    norm_num [expNegOneLower, sum_range_succ]
  have hmul : (expNegOneLower : ℝ) * Real.exp 1 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hupper hp.le).trans hnum
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos 1)).2 hmul

theorem exp_neg_one_le_upper : Real.exp (-1) ≤ (expNegOneUpper : ℝ) := by
  have hlower := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 33
  have hp : (0 : ℝ) < (expNegOneUpper : ℝ) := by
    exact_mod_cast expNegOneUpper_pos
  have hnum : (1 : ℝ) ≤ (expNegOneUpper : ℝ) *
      (∑ n ∈ range 33, (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
    norm_num [expNegOneUpper, sum_range_succ]
  have hmul : (1 : ℝ) ≤ (expNegOneUpper : ℝ) * Real.exp 1 :=
    hnum.trans (mul_le_mul_of_nonneg_left hlower hp.le)
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos 1)).2 hmul

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.expNegOneLower_le
#print axioms LambertDigits.Certificates.exp_neg_one_le_upper
