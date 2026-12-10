import LambertDigits.Applications.Classical.IdealsLogRemainder

/-! # Uniform signed logarithmic Euler remainders -/
noncomputable section
open Finset
namespace LambertDigits.NumberFields.Binary.TwistedIdeals

theorem abs_negLog_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |-Real.log (1 - x)| ≤ 2 * |x| := by
  have hlt : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := x) hlt 0
  simp only [sum_range_zero, zero_add, pow_one, abs_neg] at h ⊢
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr
  nlinarith [abs_nonneg x]

theorem abs_negLog_one_sub_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |-Real.log (1 - x) - x| ≤ 2 * x ^ 2 := by
  have hlt : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := x) hlt 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one,
    Nat.cast_one, div_one] at h
  norm_num only at h
  rw [show -Real.log (1 - x) - x = -(x + Real.log (1 - x)) by ring, abs_neg]
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr
  rw [sq_abs]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

theorem signed_negLog_pow_error {x : ℝ} (hx : |x| ≤ 1 / 2)
    {f : ℕ} (hf : 0 < f) :
    |-Real.log (1 - x ^ f) - (if f = 1 then x else 0)| ≤ 2 * x ^ 2 := by
  by_cases hf1 : f = 1
  · simpa only [hf1, pow_one, if_true] using abs_negLog_one_sub_sub_self_le hx
  · rw [if_neg hf1, sub_zero]
    have hxone : |x| ≤ 1 := by linarith
    have hpow : |x| ^ f ≤ |x| := pow_le_of_le_one (abs_nonneg x) hxone (Nat.ne_of_gt hf)
    have hpow2 : |x| ^ f ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) hxone (by omega)
    calc
      _ ≤ 2 * |x ^ f| := abs_negLog_one_sub_le (by rw [abs_pow]; exact hpow.trans hx)
      _ ≤ 2 * |x| ^ 2 := by rw [abs_pow]; gcongr
      _ = _ := by rw [sq_abs]

end LambertDigits.NumberFields.Binary.TwistedIdeals
