import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGlobalExceptions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AEB4Constants

/-! # The literal arithmetic A exception fits the L=512 certificate -/

namespace LambertDigits.Digits.Foundation.Resonant.EB4

theorem actual_far_factorial_tail_le {z X : ℕ}
    (hμ : primeReciprocalSum z X ≤ Real.log 1769472 + 1) :
    primeFactorialTail z X 344 ≤
      (Real.exp 1 * (Real.log 1769472 + 1) / 344) ^ 345 := by
  have hlog : 0 ≤ Real.log (1769472 : ℝ) + 1 := by
    have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1769472)
    linarith
  have hf := power_div_factorial_le_exp_ratio (primeReciprocalSum_nonneg z X)
    (by norm_num : 0 < (345 : ℕ))
  have hμ0 := primeReciprocalSum_nonneg z X
  have hbase : Real.exp 1 * primeReciprocalSum z X / (345 : ℝ) ≤
      Real.exp 1 * (Real.log 1769472 + 1) / 344 := by
    calc
      _ ≤ Real.exp 1 * (Real.log 1769472 + 1) / 345 := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hlog)
        (by norm_num) (by norm_num)
  exact hf.trans (pow_le_pow_left₀ (by positivity) hbase 345)

theorem actual_arithmetic_error_le {T z N : ℕ} {cut η : ℝ}
    (hμ : primeReciprocalSum z (3 * N) ≤ Real.log 1769472 + 1)
    (hRankin : primeRankinExponent T z η cut ≤ -192 * (Real.log 192 - 11 / 10)) :
    aArithmeticExceptionError 2 2 1 512 10 344 344 T z N cut η (3 / 2) ≤ error5 + error6 := by
  have hF := actual_far_factorial_tail_le hμ
  have hK := Real.exp_le_exp.mpr hRankin
  let F : ℝ := (Real.exp 1 * (Real.log 1769472 + 1) / 344) ^ 345
  let K : ℝ := Real.exp (-192 * (Real.log 192 - 11 / 10))
  have hF0 : 0 ≤ F := by
    have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1769472)
    dsimp only [F]
    positivity
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  change primeFactorialTail z (3 * N) 344 ≤ F at hF
  change Real.exp (primeRankinExponent T z η cut) ≤ K at hK
  have hmain : aArithmeticExceptionError 2 2 1 512 10 344 344 T z N cut η (3 / 2) ≤
      (3 * (523 : ℝ) * (5 / 2)) * F +
      (3 * (695 : ℝ) * (5 / 2)) * K + (12 / (4 : ℝ) ^ 10) * (F + K) := by
    unfold aArithmeticExceptionError
    norm_num
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hF (by norm_num))
      (mul_le_mul_of_nonneg_left hK (by norm_num)))
      (mul_le_mul_of_nonneg_left (add_le_add hF hK) (by norm_num))
  have rearrange (f k : ℝ) :
      (3 * (523 : ℝ) * (5 / 2)) * f +
      (3 * (695 : ℝ) * (5 / 2)) * k + (12 / (4 : ℝ) ^ 10) * (f + k) =
      (3 * 523 * (5 / 2) + 12 / (4 : ℝ) ^ 10) * f +
        (3 * 695 * (5 / 2) + 12 / (4 : ℝ) ^ 10) * k := by ring
  rw [rearrange] at hmain
  apply hmain.trans
  unfold error5 error6
  change _ ≤ ((15 / 2 : ℝ) * 524 + 18 / 4 ^ 10) * F +
    ((15 / 2 : ℝ) * 696 + 18 / 4 ^ 10) * K
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hF0)
    (mul_le_mul_of_nonneg_right (by norm_num) hK0)

end LambertDigits.Digits.Foundation.Resonant.EB4
