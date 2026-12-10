import LambertDigits.Normality.Divergence.Exponential.RoughnessScales

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem logCellH_tendsto {a : ℕ} (d : MStarDataDiv a) : Tendsto (logCellH d) atTop atTop :=
  Real.tendsto_log_atTop.comp (cellH_cast_tendsto d)

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem L0_div_nu_tendsto_zero {a : ℕ} (d : MStarDataDiv a) : Tendsto (fun Y => (L0 d Y : ℝ) / nu d Y) atTop (𝓝 0) := by
  have hp : Tendsto (fun Y => nu d Y ^ (9 / 10 : ℝ) / nu d Y) atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp (nu_tendsto d)).congr'
    filter_upwards [(nu_tendsto d).eventually_gt_atTop 0] with Y hnu
    simp only [Function.comp_apply]
    calc
      nu d Y ^ (-(1 / 10 : ℝ)) = nu d Y ^ ((9 / 10 : ℝ) - 1) := by norm_num
      _ = _ := by rw [Real.rpow_sub hnu, Real.rpow_one]
  have hi : Tendsto (fun Y => 1 / nu d Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (nu_tendsto d)
  have hu : Tendsto (fun Y => (nu d Y ^ (9 / 10 : ℝ) + 1) / nu d Y) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hp.add hi
  apply squeeze_zero'
  · filter_upwards [(nu_tendsto d).eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (Nat.cast_nonneg _) hnu
  · filter_upwards [(nu_tendsto d).eventually_gt_atTop 0] with Y hnu
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hnu.le (9 / 10 : ℝ))).le hnu.le
  · exact hu

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem logCellH_lower_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, nu d Y / 4 ≤ logCellH d Y := by
  filter_upwards [lambda_le_cellH_sq_eventually d, (lambda_tendsto d).eventually_gt_atTop 0,
    (cellH_tendsto d).eventually_gt_atTop 0,
    (nu_tendsto d).eventually_ge_atTop (2 * Real.log (8 : ℝ))]
    with Y hlam hlam0 hH hnu
  have hH0 : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hlog := Real.log_le_log hlam0 hlam
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_pos hH0 2).ne',
    Real.log_pow] at hlog
  change nu d Y ≤ Real.log (8 : ℝ) + 2 * logCellH d Y at hlog
  linarith

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem logCellH_upper_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, logCellH d Y ≤ nu d Y := by
  filter_upwards [mu_bounds_eventually d, (lambda_tendsto d).eventually_gt_atTop 0,
    (cellH_tendsto d).eventually_gt_atTop 0, (nu_tendsto d).eventually_ge_atTop 0]
    with Y hmu hlam hH hnu
  have hH0 : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hbound : (cellH d Y : ℝ)^2 ≤ lambda d Y :=
    (poissonCellHeight_sq_le (mu_nonneg d Y)).trans hmu.2
  have hlog := Real.log_le_log (pow_pos hH0 2) hbound
  rw [Real.log_pow] at hlog
  change 2 * logCellH d Y ≤ nu d Y at hlog
  linarith

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem quotient_logCellH_tendsto_zero {a : ℕ} (d : MStarDataDiv a) (f : ℕ → ℝ)
    (hf : ∀ᶠ Y in atTop, 0 ≤ f Y)
    (hlim : Tendsto (fun Y => f Y / nu d Y) atTop (𝓝 0)) :
    Tendsto (fun Y => f Y / logCellH d Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 4 * (f Y / nu d Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 4
  apply squeeze_zero' (g := fun Y => 4 * (f Y / nu d Y))
  · filter_upwards [hf, (logCellH_tendsto d).eventually_ge_atTop 0] with Y hfy hh
    exact div_nonneg hfy hh
  · filter_upwards [hf, logCellH_lower_eventually d, (nu_tendsto d).eventually_gt_atTop 0]
      with Y hfy hh hnu
    have hcmp := div_le_div_of_nonneg_left hfy (by positivity : (0 : ℝ) < nu d Y / 4) hh
    calc
      f Y / logCellH d Y ≤ f Y / (nu d Y / 4) := hcmp
      _ = 4 * (f Y / nu d Y) := by ring
  · exact hu

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem L0_div_logCellH_tendsto_zero {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y => (L0 d Y : ℝ) / logCellH d Y) atTop (𝓝 0) :=
  quotient_logCellH_tendsto_zero d _ (Eventually.of_forall fun Y => Nat.cast_nonneg _)
    (L0_div_nu_tendsto_zero d)

/-- Paper: X:gain, actual common logarithmic scale for the retained information.
-/
theorem log_inv_varrho_div_logCellH_tendsto_zero {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y => Real.log (1 / varrho d Y) / logCellH d Y) atTop (𝓝 0) :=
  quotient_logCellH_tendsto_zero d _ (Eventually.of_forall (log_inv_varrho_nonneg d))
    (log_inv_varrho_div_nu_tendsto_zero d)

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
