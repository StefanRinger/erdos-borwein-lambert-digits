import LambertDigits.MultiValue.Model.Pisot.AdaptiveCoverage
import LambertDigits.Normality.Divergence.Pisot.CouplingRates

/-! # Vanishing cost of the genuine full signed coupling

the explicit 8/lambda^4 mismatch bound is multiplied
by the true multivalue atom gain and normalized by the real entropy.
-/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

theorem logCellH_div_lambda_pow_four_tendsto :
    Tendsto (fun Y => p.logCellH Y / lambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y => nu d Y / lambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, nu, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu,
      Real.rpow_ofNat] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4)).tendsto_div_nhds_zero.comp
        (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_tendsto d.majorantModel)
  apply squeeze_zero' _ _ hlog
  · filter_upwards [p.logCellH_tendsto.eventually_ge_atTop 0] with Y hH
    exact div_nonneg hH (by positivity)
  · filter_upwards [p.logCellH_upper_eventually, p.logCellH_tendsto.eventually_ge_atTop 0]
      with Y hH hHpos
    exact div_le_div_of_nonneg_right (by linarith : p.logCellH Y ≤ nu d Y) (by positivity)

theorem log_inv_atomTheta_div_lambda_pow_four_tendsto (κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun Y => log (1 / p.atomTheta κ C Y) / lambda d Y ^ (4 : ℕ))
      atTop (𝓝 0) := by
  have hh := (p.log_inv_atomTheta_div_logCellH_tendsto κ hC).mul
    p.logCellH_div_lambda_pow_four_tendsto
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [p.logCellH_tendsto.eventually_gt_atTop 0] with Y hH
  change (_ / p.logCellH Y) * (p.logCellH Y / _) = _
  field_simp [hH.ne']

def realCouplingGainPenalty (β κ C : ℝ) (Y : ℕ) : ℝ :=
  32 * log (1 / p.atomTheta κ C Y) / (log β * lambda d Y ^ (4 : ℕ))

theorem realCouplingGainPenalty_tendsto (β κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (p.realCouplingGainPenalty β κ C) atTop (𝓝 0) := by
  have hh := (p.log_inv_atomTheta_div_lambda_pow_four_tendsto κ hC).const_mul (32 / log β)
  simp only [mul_zero] at hh
  unfold realCouplingGainPenalty
  exact hh.congr (fun Y => by ring)

#print axioms log_inv_atomTheta_div_lambda_pow_four_tendsto
#print axioms realCouplingGainPenalty_tendsto
end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
