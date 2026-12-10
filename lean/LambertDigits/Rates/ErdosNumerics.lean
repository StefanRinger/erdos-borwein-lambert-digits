import LambertDigits.Rates.ErdosExponent
import LambertDigits.Rates.ChebyshevSharp
import Mathlib.Analysis.Complex.Exponential

/-!
# Rational certificates for the effective Erdős constant

Only short exponential or logarithmic Taylor bounds occur here. There
are no prime tables and no computational decision axioms.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Rates

theorem erdos_exp_one_lower : (65 / 24 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

theorem erdosRankinParameter_mul_log_two : erdosRankinParameter * Real.log 2 = 1 := by
  unfold erdosRankinParameter
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num)]

theorem erdos_two_rpow_bound : (2 : ℝ) ^ (1 - erdosRankinParameter) ≤ 37 / 50 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show Real.log 2 * (1 - erdosRankinParameter) = Real.log 2 - 1 by
    nlinarith [erdosRankinParameter_mul_log_two], Real.exp_sub, Real.exp_log (by norm_num)]
  rw [div_le_iff₀ (Real.exp_pos 1)]
  nlinarith [erdos_exp_one_lower]

theorem erdos_log_three_lower : (13 / 12 : ℝ) ≤ Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem erdos_log_three_upper : Real.log 3 < (11 / 10 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem erdos_three_rpow_bound : (3 : ℝ) ^ (erdosRankinParameter - 1) ≤ 41 / 25 := by
  have hz : erdosRankinParameter < (289 / 200 : ℝ) := by
    rw [erdosRankinParameter, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    nlinarith [erdos_log_two_lower]
  have hlo : (49 / 100 : ℝ) < Real.log (41 / 25 : ℝ) := by
    have h := Real.sum_range_le_log_div (x := (8 / 33 : ℝ))
      (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h
    linarith
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)
    (by norm_num : (0 : ℝ) < 41 / 25)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  nlinarith [erdos_log_three_upper, erdos_log_three_lower, erdosRankinParameter_bounds.1]

theorem erdos_mean_constant_le : 2 * (Real.log 4 + (Real.exp 1)⁻¹) ≤ 19 / 5 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [erdos_exp_one_lower]
  have hi : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
  rw [log_four_eq_two_log_two]
  nlinarith [erdos_log_two_upper]

theorem erdos_correction_log_lower :
    ((29 / 20 : ℝ) ^ 2 / (2 * (1 - (29 / 20 : ℝ) / 3))) * (1 / 4) ≤
      Real.log (177 / 100 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (77 / 277 : ℝ))
    (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

theorem erdos_constant_rational_bound :
    (41 / 25 : ℝ) * ((177 / 100) * (37 / 50) / (11 / 20) + 19 / 5) ≤ 51 / 5 := by
  norm_num

theorem hundred_rpow_one_tenth_le : (100 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100)
    (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have heq : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact h.trans_eq heq

theorem small_log_rpow_ford_le_two {l : ℝ} (hl0 : 1 ≤ l) (hl1 : l ≤ 100) :
    l ^ fordExponent ≤ 2 := by
  have h0 := Real.rpow_le_rpow (by linarith : 0 ≤ l) hl1 fordExponent_pos.le
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 100)
    fordExponent_lt_one_tenth.le
  exact h0.trans (h1.trans hundred_rpow_one_tenth_le)

end LambertDigits.Rates
