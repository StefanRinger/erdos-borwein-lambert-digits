import LambertDigits.Normality.Divergence.Pisot.TorusGain

/-! # Vanishing costs of the actual change of coupling -/

noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Topology

namespace LambertDigits.Normality.Divergence.Pisot

variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem logCellH_div_lambda_pow_four_tendsto :
    Tendsto (fun Y => ActiveParameters.logCellH d Y /
      ActiveParameters.lambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y => ActiveParameters.nu d Y /
      ActiveParameters.lambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ActiveParameters.nu, Real.rpow_ofNat] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4)).tendsto_div_nhds_zero.comp
        (ActiveParameters.lambda_tendsto d)
  apply squeeze_zero' _ _ hlog
  · filter_upwards [(ActiveParameters.logCellH_tendsto d).eventually_ge_atTop 0]
      with Y hH
    exact div_nonneg hH (by positivity)
  · filter_upwards [ActiveParameters.logCellH_upper_eventually d] with Y hH
    exact div_le_div_of_nonneg_right hH (by positivity)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem log_inv_atomTheta_div_lambda_pow_four_tendsto (κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun Y => Real.log (1 / ActiveParameters.atomTheta d κ C Y) /
      ActiveParameters.lambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  have hh := (ActiveParameters.log_inv_atomTheta_div_logCellH_tendsto d κ hC).mul
    (logCellH_div_lambda_pow_four_tendsto d)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(ActiveParameters.logCellH_tendsto d).eventually_gt_atTop 0] with Y hH
  change (_ / ActiveParameters.logCellH d Y) *
      (ActiveParameters.logCellH d Y / _) = _
  field_simp [hH.ne']

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def cubeCouplingGainPenalty (β angle κ : ℝ) (Y : ℕ) : ℝ :=
  32 * Real.log (1 / ActiveParameters.atomTheta d κ
    (paperAtomConstant angle κ (paperReserveConstant angle)) Y) /
      (Real.log β * ActiveParameters.lambda d Y ^ (4 : ℕ))

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem cubeCouplingGainPenalty_tendsto {β angle κ : ℝ} (hangle : 0 < angle) :
    Tendsto (cubeCouplingGainPenalty d β angle κ) atTop (𝓝 0) := by
  have hh := (log_inv_atomTheta_div_lambda_pow_four_tendsto d κ
    (paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle))).const_mul
      (32 / Real.log β)
  simpa only [mul_zero] using hh.congr (fun Y => by
    dsimp only [cubeCouplingGainPenalty]
    ring)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem eventually_J_le_four_ell :
    ∀ᶠ Y in atTop, (ActiveParameters.J d 2 Y : ℝ) ≤
      4 * (ActiveParameters.ell d Y : ℝ) := by
  filter_upwards [ActiveParameters.J_add_one_le_two_lambda_sq_eventually d (by decide : 2 ≤ 2),
    (ActiveParameters.ell_div_lambda_sq_tendsto_one d).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (ActiveParameters.lambda_tendsto d).eventually_gt_atTop 0]
      with Y hJ hL hlambdaValue
  have hL' := (le_div_iff₀ (pow_pos hlambdaValue 2)).mp hL.le
  push_cast at hJ
  linarith

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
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

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.logCellH_div_lambda_pow_four_tendsto
#print axioms LambertDigits.Normality.Divergence.Pisot.logCellH_div_lambda_pow_four_tendsto

#check LambertDigits.Normality.Divergence.Pisot.log_inv_atomTheta_div_lambda_pow_four_tendsto
#print axioms LambertDigits.Normality.Divergence.Pisot.log_inv_atomTheta_div_lambda_pow_four_tendsto

#check LambertDigits.Normality.Divergence.Pisot.cubeCouplingGainPenalty_tendsto
#print axioms LambertDigits.Normality.Divergence.Pisot.cubeCouplingGainPenalty_tendsto

#check LambertDigits.Normality.Divergence.Pisot.eventually_J_le_four_ell
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_J_le_four_ell

#check LambertDigits.Normality.Divergence.Pisot.normalized_two_couplings_cost_le
#print axioms LambertDigits.Normality.Divergence.Pisot.normalized_two_couplings_cost_le
