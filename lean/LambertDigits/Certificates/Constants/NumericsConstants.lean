import LambertDigits.Digits.Laws.CircleEndpoints

/-!
# Rational constants for the tail and boundary remainder

The finite calculations use `norm_num` in the kernel. These statements
bound only remainder terms, not the zero-digit mass itself.
-/

namespace LambertDigits.Certificates.Constants

/-- The first five Taylor terms give `exp 2 >= 7`. -/
theorem seven_le_exp_two : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- A rational majorant for the actual upper parity constant. -/
theorem binaryParityUpper_le_four_sevenths :
    LambertDigits.Digits.Laws.binaryParityUpper ≤ (4 / 7 : ℝ) := by
  have hneg : Real.exp (-2) ≤ (1 / 7 : ℝ) := by
    calc
      Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) seven_le_exp_two
  unfold LambertDigits.Digits.Laws.binaryParityUpper
  linarith

theorem binaryParityUpper_pow_le_four_sevenths (r : ℕ) :
    LambertDigits.Digits.Laws.binaryParityUpper ^ r ≤ (4 / 7 : ℝ) ^ r :=
  pow_le_pow_left₀ LambertDigits.Digits.Laws.binaryParityUpper_pos.le
    binaryParityUpper_le_four_sevenths r

theorem binary_tail_factor_120_64 :
    (2 : ℝ) ^ 64 / (2 : ℝ) ^ 120 = 1 / (2 : ℝ) ^ 56 := by
  norm_num

/-- A purely rational remainder budget for the unmarked model. -/
theorem qTwo_rational_remainder_120_64_lt :
    (2 : ℝ) ^ 64 / (2 : ℝ) ^ 120 + 2 * (4 / 7 : ℝ) ^ 64 <
      1 / (10 : ℝ) ^ 15 := by
  norm_num

/-- A purely rational remainder budget with the general moment majorant 4. -/
theorem erdosBorwein_rational_remainder_120_64_lt :
    4 * (2 : ℝ) ^ 64 / (2 : ℝ) ^ 120 + 2 * (4 / 7 : ℝ) ^ 64 <
      1 / (10 : ℝ) ^ 15 := by
  norm_num

theorem qTwo_remainder_120_64_lt :
    (2 : ℝ) ^ 64 / (2 : ℝ) ^ 120 +
        2 * LambertDigits.Digits.Laws.binaryParityUpper ^ 64 < 1 / (10 : ℝ) ^ 15 := by
  have hq := binaryParityUpper_pow_le_four_sevenths 64
  have hr := qTwo_rational_remainder_120_64_lt
  linarith

theorem erdosBorwein_remainder_120_64_lt :
    4 * (2 : ℝ) ^ 64 / (2 : ℝ) ^ 120 +
        2 * LambertDigits.Digits.Laws.binaryParityUpper ^ 64 < 1 / (10 : ℝ) ^ 15 := by
  have hq := binaryParityUpper_pow_le_four_sevenths 64
  have hr := erdosBorwein_rational_remainder_120_64_lt
  linarith

end LambertDigits.Certificates.Constants

#check @LambertDigits.Certificates.Constants.binaryParityUpper_le_four_sevenths
#print axioms LambertDigits.Certificates.Constants.binaryParityUpper_le_four_sevenths
#check @LambertDigits.Certificates.Constants.qTwo_remainder_120_64_lt
#print axioms LambertDigits.Certificates.Constants.qTwo_remainder_120_64_lt
#check @LambertDigits.Certificates.Constants.erdosBorwein_remainder_120_64_lt
#print axioms LambertDigits.Certificates.Constants.erdosBorwein_remainder_120_64_lt
