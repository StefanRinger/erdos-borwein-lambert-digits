import LambertDigits.Rates.ShortEntropy

/-! A square-root bound retaining the true small binary-entropy remainder. -/
noncomputable section
open Real
namespace LambertDigits.Rates

/-- The natural-log binary entropy is at most twice the square root of
its small probability, including both endpoints. -/
theorem binaryEntropy_le_two_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p ≤ 2 * sqrt p := by
  have hs := sqrt_nonneg p
  have he : negMulLog p = 2 * sqrt p * negMulLog (sqrt p) := by
    nth_rw 1 [← sq_sqrt hp0]
    simp only [negMulLog_def, log_pow]
    ring
  have h1 := mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self hs)
    (show 0 ≤ 2 * sqrt p by positivity)
  have h2 := negMulLog_le_one_sub_self (show 0 ≤ 1 - p by linarith)
  rw [← he] at h1
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  nlinarith [sq_sqrt hp0]

#print axioms binaryEntropy_le_two_sqrt
end LambertDigits.Rates
