import LambertDigits.Arithmetic.Model.ParameterRatios
import LambertDigits.Arithmetic.Model.ParameterBounds

/-!
# Two separate small quantities in the void connection

The co-degree entropy rate is in `ParameterRatios`. Here the denominator
log(1/η₀), crucial for S₂*, is controlled as well. A small entropy budget
alone does not replace this second calculation.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.PaperParameter

def eta0 (Y : ℝ) : ℝ := 2 / Real.sqrt (poissonMean Y)

theorem eta0_pos {Y : ℝ} (hμ : 0 < poissonMean Y) : 0 < eta0 Y :=
  div_pos (by norm_num) (Real.sqrt_pos.mpr hμ)

theorem eta0_tendsto : Tendsto eta0 atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp poisson_mean_tendsto)).const_mul 2
  change Tendsto (fun Y => 2 / Real.sqrt (poissonMean Y)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h

theorem sqrt_eta0_tendsto :
    Tendsto (fun Y => Real.sqrt (eta0 Y)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp eta0_tendsto

theorem log_eta0_lower {Y : ℝ} (hlam : 0 < lambda Y) (hν : 16 ≤ nu Y)
    (hμ : lambda Y / 2 ≤ poissonMean Y) :
    nu Y / 4 ≤ Real.log (1 / eta0 Y) := by
  have hμpos : 0 < poissonMean Y := (by positivity : 0 < lambda Y / 2).trans_le hμ
  have hs : 0 < Real.sqrt (poissonMean Y) := Real.sqrt_pos.mpr hμpos
  have heq : 1 / eta0 Y = Real.sqrt (poissonMean Y) / 2 := by
    unfold eta0
    field_simp
  rw [heq, Real.log_div hs.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hμpos.le]
  have hl := Real.log_le_log (by positivity : 0 < lambda Y / 2) hμ
  rw [Real.log_div hlam.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hl
  change nu Y - Real.log 2 ≤ Real.log (poissonMean Y) at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem eventually_poisson_mean_ge_half_lambda :
    ∀ᶠ Y : ℝ in atTop, lambda Y / 2 ≤ poissonMean Y := by
  have hr := (tendsto_order.mp poisson_mean_div_lambda_tendsto).1 (1 / 2) (by norm_num)
  filter_upwards [hr, lambda_tendsto.eventually_gt_atTop 0] with Y hratio hlam
  have h := (lt_div_iff₀ hlam).mp hratio
  linarith

theorem eventually_log_eta0_lower :
    ∀ᶠ Y : ℝ in atTop, nu Y / 4 ≤ Real.log (1 / eta0 Y) := by
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 16,
    eventually_poisson_mean_ge_half_lambda] with Y hlam hν hμ
  exact log_eta0_lower hlam hν hμ

theorem antipin_budget_rate_bound (Y : ℝ) (hν : 16 ≤ nu Y)
    (hlog : nu Y / 4 ≤ Real.log (1 / eta0 Y)) :
    m1 Y * rhoMajorant Y * Real.log (w Y + 1) / Real.log (1 / eta0 Y) ≤
      24 * (Real.log (nu Y) / (nu Y) ^ (1 / 4 : ℝ)) := by
  have hn : 0 < nu Y := by linarith
  have hl : 0 ≤ Real.log (nu Y) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ m1 Y := Real.rpow_nonneg hn.le _
  have hden : 0 < nu Y / 4 := by positivity
  have hρ := rho_majorant_le_one Y hν
  have hw : Real.log (w Y + 1) ≤ 6 * Real.log (nu Y) := by
    have hw := log_w_le Y (by linarith)
    have hs := log_shift_le_twice Y (by linarith)
    linarith
  have hnum : m1 Y * rhoMajorant Y * Real.log (w Y + 1) ≤
      m1 Y * (6 * Real.log (nu Y)) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hρ hm) hw
      (log_w_nonneg Y) (by simpa using hm)
    simpa only [mul_one] using h
  have hnum0 : 0 ≤ m1 Y * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg hm (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  calc
    _ ≤ (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) / (nu Y / 4) :=
      div_le_div_of_nonneg_left hnum0 hden hlog
    _ ≤ (m1 Y * (6 * Real.log (nu Y))) / (nu Y / 4) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = _ := by
      have hp : (nu Y) ^ (3 / 4 : ℝ) * (nu Y) ^ (1 / 4 : ℝ) = nu Y := by
        rw [← Real.rpow_add hn]
        norm_num
      have hp0 : (nu Y) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      have hh := congrArg (fun z : ℝ => 24 * Real.log (nu Y) * z) hp
      unfold m1
      field_simp
      nlinarith

theorem antipin_budget_rate_tendsto :
    Tendsto (fun Y => m1 Y * rhoMajorant Y * Real.log (w Y + 1) /
      Real.log (1 / eta0 Y)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y => 24 * (Real.log (nu Y) / (nu Y) ^ (1 / 4 : ℝ)))
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hn hd
    have hν : 0 ≤ nu Y := by linarith
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hν _) (rho_majorant_nonneg Y))
        (log_w_nonneg Y)
    · linarith
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hn hd
    exact antipin_budget_rate_bound Y hn hd
  · simpa only [pow_one, mul_zero] using
      (log_nu_pow_div_tendsto (1 / 4) (by norm_num) 1).const_mul 24

#print axioms antipin_budget_rate_tendsto

end LambertDigits.Arithmetic.Model.PaperParameter
