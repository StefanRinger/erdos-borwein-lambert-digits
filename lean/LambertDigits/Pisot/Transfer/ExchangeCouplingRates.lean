import LambertDigits.Pisot.Transfer.ExchangeTorusGain

/-! # Vanishing costs of the actual change of coupling -/

noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Topology

namespace LambertDigits.Pisot.Transfer

variable {a : ℕ} (d : MStarData a)

theorem logCellH_div_lambda_pow_four_tendsto :
    Tendsto (fun Y => ExponentialParameters.logCellH d Y /
      ExponentialParameters.lambda Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y => ExponentialParameters.nu Y /
      ExponentialParameters.lambda Y ^ (4 : ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ExponentialParameters.nu, Real.rpow_ofNat] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4)).tendsto_div_nhds_zero.comp
        ExponentialParameters.lambda_tendsto
  apply squeeze_zero' _ _ hlog
  · filter_upwards [(ExponentialParameters.logCellH_tendsto d).eventually_ge_atTop 0]
      with Y hH
    exact div_nonneg hH (by positivity)
  · filter_upwards [ExponentialParameters.logCellH_upper_eventually d] with Y hH
    exact div_le_div_of_nonneg_right hH (by positivity)

theorem log_inv_atomTheta_div_lambda_pow_four_tendsto (κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun Y => Real.log (1 / ExponentialParameters.atomTheta d κ C Y) /
      ExponentialParameters.lambda Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  have hh := (ExponentialParameters.log_inv_atomTheta_div_logCellH_tendsto d κ hC).mul
    (logCellH_div_lambda_pow_four_tendsto d)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(ExponentialParameters.logCellH_tendsto d).eventually_gt_atTop 0] with Y hH
  change (_ / ExponentialParameters.logCellH d Y) *
      (ExponentialParameters.logCellH d Y / _) = _
  field_simp [hH.ne']

def cubeCouplingGainPenalty (β angle κ : ℝ) (Y : ℕ) : ℝ :=
  32 * Real.log (1 / ExponentialParameters.atomTheta d κ
    (paperAtomConstant angle κ (paperReserveConstant angle)) Y) /
      (Real.log β * ExponentialParameters.lambda Y ^ (4 : ℕ))

theorem cubeCouplingGainPenalty_tendsto {β angle κ : ℝ} (hangle : 0 < angle) :
    Tendsto (cubeCouplingGainPenalty d β angle κ) atTop (𝓝 0) := by
  have hh := (log_inv_atomTheta_div_lambda_pow_four_tendsto d κ
    (paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle))).const_mul
      (32 / Real.log β)
  simpa only [mul_zero] using hh.congr (fun Y => by
    dsimp only [cubeCouplingGainPenalty]
    ring)

theorem eventually_J_le_four_ell {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ Y in atTop, (ExponentialParameters.J eta 2 Y : ℝ) ≤
      4 * (ExponentialParameters.ell Y : ℝ) := by
  filter_upwards [ExponentialParameters.J_add_one_le_two_lambda_sq_eventually heta (by decide : 2 ≤ 2),
    ExponentialParameters.ell_div_lambda_sq_tendsto_one.eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    ExponentialParameters.lambda_tendsto.eventually_gt_atTop 0]
      with Y hJ hL hlambdaValue
  have hL' := (le_div_iff₀ (pow_pos hlambdaValue 2)).mp hL.le
  push_cast at hJ
  linarith

/-- Two four-over-lambda-four couplings cost at most this penalty after
binary score and true entropy normalization. -/
theorem normalized_two_couplings_cost_le {β theta M ell J lambdaValue : ℝ}
    (hβ : 1 < β) (hθ : 0 < theta ∧ theta ≤ 1)
    (hM : 0 < M) (hL : 0 < ell) (hJ : J ≤ 4 * ell) :
    (M * J * (8 / lambdaValue ^ (4 : ℕ)) * Real.log (1 / theta) / Real.log 2) /
      (M * ell * Real.logb 2 β) ≤
        32 * Real.log (1 / theta) / (Real.log β * lambdaValue ^ (4 : ℕ)) := by
  by_cases hlambdaValue : lambdaValue = 0
  · simp [hlambdaValue]
  have hlogβ := Real.log_pos hβ
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogθ : 0 ≤ Real.log (1 / theta) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  have hh := mul_le_mul_of_nonneg_right hJ
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hlogθ)
      (mul_nonneg hlogβ.le (by positivity : 0 ≤ lambdaValue ^ (4 : ℕ))))
  have hh' := div_le_div_of_nonneg_right hh hL.le
  calc
    (M * J * (8 / lambdaValue ^ (4 : ℕ)) * Real.log (1 / theta) / Real.log 2) /
        (M * ell * Real.logb 2 β) =
      J * (8 * Real.log (1 / theta) /
        (Real.log β * lambdaValue ^ (4 : ℕ))) / ell := by
      unfold Real.logb
      field_simp [hM.ne', hL.ne', hlogβ.ne', hlog2.ne', hlambdaValue] <;> ring
    _ ≤ (4 * ell) * (8 * Real.log (1 / theta) /
        (Real.log β * lambdaValue ^ (4 : ℕ))) / ell := hh'
    _ = 32 * Real.log (1 / theta) /
        (Real.log β * lambdaValue ^ (4 : ℕ)) := by
      field_simp [hL.ne', hlogβ.ne', hlambdaValue] <;> ring

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cubeCouplingGainPenalty_tendsto
#print axioms LambertDigits.Pisot.Transfer.normalized_two_couplings_cost_le
