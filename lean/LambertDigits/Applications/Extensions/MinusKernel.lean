
import LambertDigits.Pisot.Transfer.QuadraticLambert
import LambertDigits.Applications.Extensions.OddDivisorSeries

/-! # The convergent negative reciprocal kernel

This is the already proved Lambert difference, with its literal reciprocal
kernel made explicit. It introduces no assumption on arithmetic coefficients.
-/

noncomputable section

namespace LambertDigits.NumberFields.Quadratic

theorem summable_minusKernel {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ+ => (1 : ℝ) /
      (β ^ (n : ℕ) - (β ^ (n : ℕ))⁻¹)) := by
  have hβ2 : 1 < β ^ 2 := one_lt_pow₀ hβ (by decide : 2 ≠ 0)
  apply ((LambertDigits.Pisot.Transfer.summable_erdosBorweinBeta hβ).sub
    (LambertDigits.Pisot.Transfer.summable_erdosBorweinBeta hβ2)).congr
  intro n
  have hpow : (β ^ (n : ℕ)) ^ 2 = (β ^ 2) ^ (n : ℕ) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (n : ℕ) 2]
  simpa only [hpow] using
    (LambertDigits.Pisot.Transfer.reciprocal_quadratic_kernel (one_lt_pow₀ hβ n.pos.ne')).symm

theorem tsum_minusKernel_eq_oddDivisorSum {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, (1 : ℝ) / (β ^ (n : ℕ) - (β ^ (n : ℕ))⁻¹)) =
      LambertDigits.Pisot.Geometry.betaSeries β LambertDigits.Pisot.Transfer.oddDivisorSum := by
  have hβ2 : 1 < β ^ 2 := one_lt_pow₀ hβ (by decide : 2 ≠ 0)
  rw [LambertDigits.Pisot.Transfer.betaSeries_oddDivisorSum_eq_lambertDifference hβ]
  unfold LambertDigits.Pisot.Transfer.erdosBorweinBeta
  rw [← (LambertDigits.Pisot.Transfer.summable_erdosBorweinBeta hβ).tsum_sub
    (LambertDigits.Pisot.Transfer.summable_erdosBorweinBeta hβ2)]
  apply tsum_congr
  intro n
  have hpow : (β ^ (n : ℕ)) ^ 2 = (β ^ 2) ^ (n : ℕ) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (n : ℕ) 2]
  simpa only [hpow] using
    LambertDigits.Pisot.Transfer.reciprocal_quadratic_kernel (one_lt_pow₀ hβ n.pos.ne')

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.summable_minusKernel
#print axioms LambertDigits.NumberFields.Quadratic.tsum_minusKernel_eq_oddDivisorSum
