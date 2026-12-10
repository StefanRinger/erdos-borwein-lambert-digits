import LambertDigits.Rates.Parameters

/-! Elementary limits and exact power identities for the corrected rates. -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Rates

theorem dilationPower_div_tendsto_zero :
    Tendsto (fun ν : ℝ => ν ^ dilationExponent / ν) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop budgetExponent_pos
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  rw [show -budgetExponent = dilationExponent - 1 by rw [budgetExponent_eq_one_sub]; ring]
  rw [Real.rpow_sub hν, Real.rpow_one]

theorem budgetWeight_tendsto_zero : Tendsto budgetWeight atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop budgetExponent_pos).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  simp only [budgetWeight, Real.rpow_neg hν.le, div_eq_mul_inv]
  ring

theorem wordRate_eq_budget_root {ν : ℝ} (hν : 1 ≤ ν) :
    wordRate ν = (budgetWeight ν) ^ (1 / 3 : ℝ) := by
  have hν0 : 0 ≤ ν := by linarith
  unfold wordRate
  rw [budgetWeight, Real.mul_rpow (Real.rpow_nonneg hν0 _) (Real.log_nonneg hν)]
  rw [← Real.rpow_mul hν0]
  congr 1
  unfold wordExponent
  congr 1
  ring

theorem entropyRate_eq_budget_root {ν : ℝ} (hν : 1 ≤ ν) :
    entropyRate ν = (budgetWeight ν) ^ (1 / 2 : ℝ) := by
  have hν0 : 0 ≤ ν := by linarith
  unfold entropyRate
  rw [budgetWeight, Real.mul_rpow (Real.rpow_nonneg hν0 _) (Real.log_nonneg hν)]
  rw [← Real.rpow_mul hν0]
  congr 1
  unfold entropyExponent
  congr 1
  ring

theorem wordRate_tendsto_zero : Tendsto wordRate atTop (𝓝 0) := by
  have h := budgetWeight_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have h' : Tendsto (fun ν => (budgetWeight ν) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ν hν
  exact (wordRate_eq_budget_root hν).symm

theorem entropyRate_tendsto_zero : Tendsto entropyRate atTop (𝓝 0) := by
  have h := budgetWeight_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have h' : Tendsto (fun ν => (budgetWeight ν) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ν hν
  exact (entropyRate_eq_budget_root hν).symm

end LambertDigits.Rates
