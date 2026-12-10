import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessScales

/-! Common logarithmic denominator for the literal gain calculation. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

set_option backward.isDefEq.respectTransparency false

def logCellH {a : ℕ} (d : MStarData a) (Y : ℕ) : ℝ := Real.log (cellH d Y : ℝ)

theorem logCellH_tendsto {a : ℕ} (d : MStarData a) : Tendsto (logCellH d) atTop atTop :=
  Real.tendsto_log_atTop.comp (cellH_cast_tendsto d)

theorem L0_div_nu_tendsto_zero : Tendsto (fun Y => (L0 Y : ℝ) / nu Y) atTop (𝓝 0) := by
  have hp : Tendsto (fun Y => nu Y ^ (9 / 10 : ℝ) / nu Y) atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp nu_tendsto).congr'
    filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
    simp only [Function.comp_apply]
    calc
      nu Y ^ (-(1 / 10 : ℝ)) = nu Y ^ ((9 / 10 : ℝ) - 1) := by norm_num
      _ = _ := by rw [Real.rpow_sub hnu, Real.rpow_one]
  have hi : Tendsto (fun Y => 1 / nu Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nu_tendsto
  have hu : Tendsto (fun Y => (nu Y ^ (9 / 10 : ℝ) + 1) / nu Y) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hp.add hi
  apply squeeze_zero'
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (Nat.cast_nonneg _) hnu
  · filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hnu.le (9 / 10 : ℝ))).le hnu.le
  · exact hu

theorem logCellH_lower_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, nu Y / 4 ≤ logCellH d Y := by
  filter_upwards [lambda_le_cellH_sq_eventually d, lambda_tendsto.eventually_gt_atTop 0,
    (cellH_tendsto d).eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop (2 * Real.log (8 / d.κ₀))]
    with Y hlam hlam0 hH hnu
  have hH0 : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hlog := Real.log_le_log hlam0 hlam
  rw [Real.log_mul (div_pos (by norm_num) d.κ₀_pos).ne' (pow_pos hH0 2).ne',
    Real.log_pow] at hlog
  change nu Y ≤ Real.log (8 / d.κ₀) + 2 * logCellH d Y at hlog
  linarith

theorem logCellH_upper_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, logCellH d Y ≤ nu Y := by
  filter_upwards [mu_bounds_eventually d, lambda_tendsto.eventually_gt_atTop 0,
    (cellH_tendsto d).eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop (Real.log (2 * d.κ₀))]
    with Y hmu hlam0 hH hnu
  have hH0 : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hbound : (cellH d Y : ℝ)^2 ≤ 2 * d.κ₀ * lambda Y :=
    (poissonCellHeight_sq_le (mu_nonneg d Y)).trans hmu.2
  have hlog := Real.log_le_log (pow_pos hH0 2) hbound
  rw [Real.log_pow, Real.log_mul (mul_pos (by norm_num) d.κ₀_pos).ne' hlam0.ne'] at hlog
  change 2 * logCellH d Y ≤ Real.log (2 * d.κ₀) + nu Y at hlog
  linarith

theorem quotient_logCellH_tendsto_zero {a : ℕ} (d : MStarData a) (f : ℕ → ℝ)
    (hf : ∀ᶠ Y in atTop, 0 ≤ f Y)
    (hlim : Tendsto (fun Y => f Y / nu Y) atTop (𝓝 0)) :
    Tendsto (fun Y => f Y / logCellH d Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 4 * (f Y / nu Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 4
  apply squeeze_zero' (g := fun Y => 4 * (f Y / nu Y))
  · filter_upwards [hf, (logCellH_tendsto d).eventually_ge_atTop 0] with Y hfy hh
    exact div_nonneg hfy hh
  · filter_upwards [hf, logCellH_lower_eventually d, nu_tendsto.eventually_gt_atTop 0]
      with Y hfy hh hnu
    have hcmp := div_le_div_of_nonneg_left hfy (by positivity : (0 : ℝ) < nu Y / 4) hh
    calc
      f Y / logCellH d Y ≤ f Y / (nu Y / 4) := hcmp
      _ = 4 * (f Y / nu Y) := by ring
  · exact hu

theorem L0_div_logCellH_tendsto_zero {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => (L0 Y : ℝ) / logCellH d Y) atTop (𝓝 0) :=
  quotient_logCellH_tendsto_zero d _ (Eventually.of_forall fun Y => Nat.cast_nonneg _)
    L0_div_nu_tendsto_zero

theorem log_inv_varrho_div_logCellH_tendsto_zero {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => Real.log (1 / varrho Y) / logCellH d Y) atTop (𝓝 0) :=
  quotient_logCellH_tendsto_zero d _ (Eventually.of_forall log_inv_varrho_nonneg)
    log_inv_varrho_div_nu_tendsto_zero

#print axioms L0_div_nu_tendsto_zero
#print axioms logCellH_lower_eventually
#print axioms L0_div_logCellH_tendsto_zero
#print axioms log_inv_varrho_div_logCellH_tendsto_zero

end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
