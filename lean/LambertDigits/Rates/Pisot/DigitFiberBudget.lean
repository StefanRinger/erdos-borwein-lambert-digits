import LambertDigits.Rates.Pisot.DigitDyadicEntropy
import LambertDigits.Rates.Pisot.AlphabetScales

/-! # The actual digit-fiber error on the optimized arithmetic scale -/
noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

theorem digitFiberRateConstant_nonneg {β : ℝ} (hβ : IsPisot β) (K : ℕ) :
    0≤digitFiberRateConstant hβ K := by
  have hC : (1:ℝ)≤(digitFiberConstant hβ K:ℝ) := by
    exact_mod_cast (digitFiberConstant_pos hβ K)
  have hc := logb_nonneg (by norm_num : (1:ℝ)<2) hC
  have hq : (0:ℝ)≤pisotDegree β := Nat.cast_nonneg _
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2)
    (by linarith : 1≤2*(pisotDegree β:ℝ)+1)
  have hlog : 0<log (2:ℝ) := log_pos (by norm_num)
  unfold digitFiberRateConstant
  positivity

/-- The proved geometric loss is below the optimized scalar budget. -/
theorem digitFiber_budget_eventually {a : ℕ} (d : MStarDataDiv a)
    {β : ℝ} (hβ : IsPisot β) (K : ℕ) :
    ∀ᶠ Y in atTop,
      digitFiberRateConstant hβ K*log ((LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+1)/
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ) ≤
      (4*digitFiberRateConstant hβ K)*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  filter_upwards [LambertDigits.Rates.Arithmetic.inv_lambda_le_budget_eventually d] with Y hb
  have hc := digitFiberRateConstant_nonneg hβ K
  have hh := mul_le_mul_of_nonneg_left (retained_log_ratio_le_inv_mass d Y) hc
  have hw := mul_le_mul_of_nonneg_left hb (show 0≤4*digitFiberRateConstant hβ K by positivity)
  calc
    _ ≤ digitFiberRateConstant hβ K*(4/LambertDigits.Rates.Arithmetic.lambda d Y) :=
      by simpa only [mul_div_assoc] using hh
    _ ≤ _ := by convert hw using 1 <;> ring

#print axioms digitFiber_budget_eventually
end LambertDigits.Rates.Pisot
