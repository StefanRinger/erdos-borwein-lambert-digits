import LambertDigits.NumberFields.Galois.ResonanceMean
import LambertDigits.Arithmetic.Model.KernelRates
import LambertDigits.Arithmetic.Model.PoissonTailRates

/-! # The normalized kernel errors at the active Poisson mean -/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology

namespace LambertDigits.NumberFields.Galois.ActiveSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter

def eta (P₀ : Set ℕ) (Y : ℝ) : ℝ := 2 / Real.sqrt (mean P₀ Y)

theorem eta_tendsto {P₀ : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) : Tendsto (eta P₀) atTop (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (mean_tendsto hκ hM))).const_mul 2
  change Tendsto (fun Y => 2 / Real.sqrt (mean P₀ Y)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using hh

theorem eventually_log_eta_lower {P₀ : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    ∀ᶠ Y : ℝ in atTop, nu Y / 4 ≤ Real.log (1 / eta P₀ Y) := by
  filter_upwards [mean_eventually_lower hκ hM, lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop (4 * |Real.log (κ / 2)| + 8)] with Y hμ hlam hnu
  have hhalf : 0 < κ / 2 := by positivity
  have hμpos : 0 < mean P₀ Y := (mul_pos hhalf hlam).trans_le hμ
  have hs : 0 < Real.sqrt (mean P₀ Y) := Real.sqrt_pos.mpr hμpos
  have heq : 1 / eta P₀ Y = Real.sqrt (mean P₀ Y) / 2 := by
    unfold eta
    field_simp
  rw [heq, Real.log_div hs.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hμpos.le]
  have hl := Real.log_le_log (mul_pos hhalf hlam) hμ
  rw [Real.log_mul hhalf.ne' hlam.ne'] at hl
  change Real.log (κ / 2) + nu Y ≤ Real.log (mean P₀ Y) at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have habs := neg_abs_le (Real.log (κ / 2))
  linarith [abs_nonneg (Real.log (κ / 2))]

/-- A fixed multiple of the original antipinning budget dominates the new one.
This reuses the original full-prime rate proof, rather than repeating it. -/
theorem antipin_rate_tendsto {P₀ : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    Tendsto (fun Y => m1 Y * rhoMajorant Y * Real.log (w Y + 1) /
      Real.log (1 / eta P₀ Y)) atTop (𝓝 0) := by
  have hmu := (tendsto_order.mp poisson_mean_div_lambda_tendsto).2 2 (by norm_num)
  have hlogold : ∀ᶠ Y : ℝ in atTop, Real.log (1 / eta0 Y) ≤ nu Y := by
    filter_upwards [hmu, lambda_tendsto.eventually_gt_atTop 0,
      poisson_mean_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 1]
      with Y hm hlam hpos hnu
    have hmul : poissonMean Y ≤ 2 * lambda Y := (div_le_iff₀ hlam).mp hm.le
    have hs : 0 < Real.sqrt (poissonMean Y) := Real.sqrt_pos.mpr hpos
    have heq : 1 / eta0 Y = Real.sqrt (poissonMean Y) / 2 := by unfold eta0; field_simp
    rw [heq, Real.log_div hs.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hpos.le]
    have hl := Real.log_le_log hpos hmul
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlam.ne'] at hl
    change Real.log (poissonMean Y) ≤ Real.log 2 + nu Y at hl
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  apply squeeze_zero' (g := fun Y => 4 * (m1 Y * rhoMajorant Y *
    Real.log (w Y + 1) / Real.log (1 / eta0 Y)))
  · filter_upwards [eventually_log_eta_lower hκ hM, nu_tendsto.eventually_ge_atTop 1]
      with Y hd hnu
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (rho_majorant_nonneg Y)) (log_w_nonneg Y)) (by linarith)
  · filter_upwards [eventually_log_eta_lower hκ hM, eventually_log_eta0_lower,
      hlogold, nu_tendsto.eventually_ge_atTop 16] with Y hd hdo hdu hnu
    have hnum : 0 ≤ m1 Y * rhoMajorant Y * Real.log (w Y + 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (rho_majorant_nonneg Y)) (log_w_nonneg Y)
    have ha : 0 < Real.log (1 / eta P₀ Y) := by linarith
    have hb : 0 < Real.log (1 / eta0 Y) := by linarith
    have hratio : (1 : ℝ) / Real.log (1 / eta P₀ Y) ≤
        4 / Real.log (1 / eta0 Y) := by
      apply (div_le_div_iff₀ ha hb).mpr
      linarith
    have hh := mul_le_mul_of_nonneg_left hratio hnum
    calc
      _ = (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) *
          (1 / Real.log (1 / eta P₀ Y)) := by ring
      _ ≤ (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) *
          (4 / Real.log (1 / eta0 Y)) := hh
      _ = _ := by ring
  · simpa only [mul_zero] using antipin_budget_rate_tendsto.const_mul 4

/-- The active S₂ majorant tends to zero with unchanged geometry rates. -/
theorem S2_majorant_tendsto {P₀ : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (A h : ℝ) :
    Tendsto (fun Y => 2 * Real.sqrt (eta P₀ Y) +
      3 * m1 Y * LambertDigits.Arithmetic.Model.PaperArray.normBudget A h Y / Real.log (1 / eta P₀ Y))
      atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp (eta_tendsto hκ hM)).const_mul 2
  have hb := (antipin_rate_tendsto hκ hM).const_mul (36 * A / h)
  have hh := hs.add hb
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hh
  apply hh.congr
  intro Y
  simp only [Function.comp_apply]
  unfold LambertDigits.Arithmetic.Model.PaperArray.normBudget
  ring

/-- The full-prime exponential tail already bounds the active tail. -/
theorem tail_le_full (P₀ : Set ℕ) (Y : ℝ) (cut : ℕ) :
    Real.exp (mean P₀ Y) / (2 : ℝ) ^ cut ≤ Real.exp (poissonMean Y) / (2 : ℝ) ^ cut :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mean_le_full P₀ Y)) (by positivity)

#print axioms eventually_log_eta_lower
#print axioms antipin_rate_tendsto
#print axioms S2_majorant_tendsto

end LambertDigits.NumberFields.Galois.ActiveSourceModel
