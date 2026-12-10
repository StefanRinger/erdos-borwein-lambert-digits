import LambertDigits.Rates.CellRoughness

/-! # Elementary domination by the corrected error budget -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Rates

theorem rpow_le_budgetWeight_eventually {e : ℝ} (he : e ≤ -budgetExponent) :
    ∀ᶠ ν : ℝ in atTop, ν^e ≤ budgetWeight ν := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with ν hν hlog
  have hp := Real.rpow_le_rpow_of_exponent_le hν he
  have hh := mul_le_mul_of_nonneg_left hlog (rpow_nonneg (by linarith : 0 ≤ ν) (-budgetExponent))
  unfold budgetWeight
  nlinarith

theorem inv_le_budgetWeight_eventually :
    ∀ᶠ ν : ℝ in atTop, 1 / ν ≤ budgetWeight ν := by
  have he : (-1 : ℝ) ≤ -budgetExponent := by
    rw [budgetExponent_eq_one_sub]
    linarith [dilationExponent_pos]
  simpa only [rpow_neg_one, one_div] using rpow_le_budgetWeight_eventually he

namespace Arithmetic
variable {a : ℕ}

theorem nu_rpow_le_D_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (m : ℝ) :
    ∀ᶠ Y in atTop, (nu d Y)^m ≤ (D d Y : ℝ) := by
  have ht := ((isLittleO_log_rpow_atTop dilationExponent_pos).tendsto_div_nhds_zero.const_mul m).comp
    (nu_tendsto d)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    log_D_lower_eventually d] with Y hm hD
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hm' : m * log (nu d Y) / (nu d Y)^dilationExponent ≤ 1 / 2 := by
    simpa only [Function.comp_apply, mul_div_assoc] using hm
  have hb := (div_le_iff₀ hp).mp hm'
  rw [rpow_def_of_pos hn, ← exp_log (Nat.cast_pos.mpr (D_pos d Y))]
  apply exp_le_exp.mpr
  linarith

theorem nu_rpow_le_cellH_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (m : ℝ) :
    ∀ᶠ Y in atTop, (nu d Y)^m ≤ (cellH d Y : ℝ) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul m).comp (nu_tendsto d)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    logCellH_lower_eventually d, (cellH_tendsto d).eventually_gt_atTop 0]
    with Y hm hH hpos
  have hn := activeNu_pos d (Y : ℝ)
  have hm' : m * log (nu d Y) / nu d Y ≤ 1 / 4 := by
    simpa only [Function.comp_apply, id_eq, mul_div_assoc] using hm
  have hb := (div_le_iff₀ hn).mp hm'
  rw [rpow_def_of_pos hn, ← exp_log (Nat.cast_pos.mpr hpos)]
  apply exp_le_exp.mpr
  change nu d Y / 4 ≤ log (cellH d Y : ℝ) at hH
  linarith

theorem nu_rpow_le_lambda_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (m : ℝ) :
    ∀ᶠ Y in atTop, (nu d Y)^m ≤ lambda d Y := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul m).comp (nu_tendsto d)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with Y hm
  have hn := activeNu_pos d (Y : ℝ)
  have hm' : m * log (nu d Y) / nu d Y ≤ 1 := by
    simpa only [Function.comp_apply, id_eq, mul_div_assoc] using hm
  have hb := (div_le_iff₀ hn).mp hm'
  have he : exp (nu d Y) = lambda d Y := exp_log (d.activeScale_pos (Y : ℝ))
  rw [rpow_def_of_pos hn, ← he]
  apply exp_le_exp.mpr
  change log (nu d Y) * m ≤ nu d Y
  linarith

end Arithmetic
end LambertDigits.Rates
