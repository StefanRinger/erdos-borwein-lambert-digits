import LambertDigits.PrimeInputs.LargeHeightUnsmoothing
import LambertDigits.PrimeInputs.LargeHeightPrimePowers

/-! # The established transition from the smoothed Euler series to the prime block -/

noncomputable section
open scoped BigOperators

namespace LambertDigits.PrimeInputs

def smoothedEulerBlock {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a b : ℝ) : ℂ :=
  ∑' n : ℕ, logEulerCoeff χ t n * ((expTruncation b n - expTruncation a n : ℝ) : ℂ)

theorem norm_smoothed_euler_block_sub_log_euler_block_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖smoothedEulerBlock χ t a b - logEulerBlock χ t a b‖ ≤ 6 :=
  norm_exp_block_sub_sharp_block_le (logEulerCoeff χ t) (norm_log_euler_coeff_le χ t) ha hab

/-- Only the analytic estimate of the smoothed block remains.
Removal of smoothing and higher prime powers is fully established here. -/
theorem norm_prime_block_sum_le_smoothed_euler_block {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖primeBlockSum χ t a b‖ ≤
      ‖smoothedEulerBlock χ t a b‖ + 6 + primePowerConstant := by
  have hdiff : ‖smoothedEulerBlock χ t a b - primeBlockSum χ t a b‖ ≤
      6 + primePowerConstant := by
    calc
      _ = ‖(smoothedEulerBlock χ t a b - logEulerBlock χ t a b) +
          (logEulerBlock χ t a b - primeBlockSum χ t a b)‖ := by congr 1; ring
      _ ≤ ‖smoothedEulerBlock χ t a b - logEulerBlock χ t a b‖ +
          ‖logEulerBlock χ t a b - primeBlockSum χ t a b‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_smoothed_euler_block_sub_log_euler_block_le χ t ha hab)
        (norm_log_euler_block_sub_prime_block_sum_le χ t a b)
  calc
    _ = ‖smoothedEulerBlock χ t a b -
        (smoothedEulerBlock χ t a b - primeBlockSum χ t a b)‖ := by congr 1; ring
    _ ≤ ‖smoothedEulerBlock χ t a b‖ +
        ‖smoothedEulerBlock χ t a b - primeBlockSum χ t a b‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

#print axioms norm_prime_block_sum_le_smoothed_euler_block

end LambertDigits.PrimeInputs
