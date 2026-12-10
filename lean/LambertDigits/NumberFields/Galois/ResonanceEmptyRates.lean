import LambertDigits.NumberFields.Galois.ResonanceRates

/-! # Fixed enlargement of the active atom cap under whole-height projection -/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology

namespace LambertDigits.NumberFields.Galois.ActiveSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter

theorem scaled_eta_tendsto {P₀ : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (A : ℝ) :
    Tendsto (fun Y => A * eta P₀ Y) atTop (𝓝 0) := by
  simpa only [mul_zero] using (eta_tendsto hκ hM).const_mul A

theorem log_inv_mul_eta {A e : ℝ} (hA : A ≠ 0) (he : e ≠ 0) :
    Real.log (1 / (A * e)) = Real.log (1 / e) - Real.log A := by
  rw [one_div, Real.log_inv, Real.log_mul hA he, one_div, Real.log_inv]
  ring

theorem eventually_log_scaled_half {P₀ : Set ℕ} {κ A : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (hA : 0 < A) :
    ∀ᶠ Y : ℝ in atTop,
      0 < eta P₀ Y ∧ 0 < Real.log (1 / eta P₀ Y) ∧
      Real.log (1 / eta P₀ Y) / 2 ≤ Real.log (1 / (A * eta P₀ Y)) := by
  filter_upwards [eventually_log_eta_lower hκ hM,
    (mean_tendsto hκ hM).eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop (8 * |Real.log A| + 1)] with Y hlog hμ hν
  have he : 0 < eta P₀ Y := by unfold eta; positivity
  refine ⟨he, ?_, ?_⟩
  · linarith [abs_nonneg (Real.log A)]
  · rw [log_inv_mul_eta hA.ne' he.ne']
    linarith [le_abs_self (Real.log A), abs_nonneg (Real.log A)]

theorem scaled_antipin_rate_tendsto {P₀ : Set ℕ} {κ A : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (hA : 0 < A) :
    Tendsto (fun Y => m1 Y * rhoMajorant Y * Real.log (w Y + 1) /
      Real.log (1 / (A * eta P₀ Y))) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y => 2 * (m1 Y * rhoMajorant Y * Real.log (w Y + 1) /
      Real.log (1 / eta P₀ Y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (antipin_rate_tendsto hκ hM).const_mul 2
  apply squeeze_zero' (g := fun Y => 2 * (m1 Y * rhoMajorant Y * Real.log (w Y + 1) /
    Real.log (1 / eta P₀ Y))) _ _ hmajor
  · filter_upwards [eventually_log_scaled_half hκ hM hA,
      nu_tendsto.eventually_ge_atTop 1] with Y hlog hν
    have hnum : 0 ≤ m1 Y * rhoMajorant Y * Real.log (w Y + 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (rho_majorant_nonneg Y)) (log_w_nonneg Y)
    exact div_nonneg hnum (by linarith [hlog.2.1, hlog.2.2])
  · filter_upwards [eventually_log_scaled_half hκ hM hA,
      nu_tendsto.eventually_ge_atTop 1] with Y hlog hν
    have hnum : 0 ≤ m1 Y * rhoMajorant Y * Real.log (w Y + 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (rho_majorant_nonneg Y)) (log_w_nonneg Y)
    have hscaled : 0 < Real.log (1 / (A * eta P₀ Y)) := by
      linarith [hlog.2.1, hlog.2.2]
    have hrecip : (1 : ℝ) / Real.log (1 / (A * eta P₀ Y)) ≤
        2 / Real.log (1 / eta P₀ Y) := by
      apply (div_le_div_iff₀ hscaled hlog.2.1).mpr
      linarith [hlog.2.2]
    have hh := mul_le_mul_of_nonneg_left hrecip hnum
    calc
      _ = (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) *
          (1 / Real.log (1 / (A * eta P₀ Y))) := by ring
      _ ≤ (m1 Y * rhoMajorant Y * Real.log (w Y + 1)) *
          (2 / Real.log (1 / eta P₀ Y)) := hh
      _ = _ := by ring

theorem scaled_S2_majorant_tendsto {P₀ : Set ℕ} {κ A : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (hA : 0 < A) (C h : ℝ) :
    Tendsto (fun Y => 2 * Real.sqrt (A * eta P₀ Y) +
      3 * m1 Y * LambertDigits.Arithmetic.Model.PaperArray.normBudget C h Y /
        Real.log (1 / (A * eta P₀ Y))) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (scaled_eta_tendsto hκ hM A)).const_mul 2
  have hb := (scaled_antipin_rate_tendsto hκ hM hA).const_mul (36 * C / h)
  have hh := hs.add hb
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hh
  apply hh.congr
  intro Y
  simp only [Function.comp_apply]
  unfold LambertDigits.Arithmetic.Model.PaperArray.normBudget
  ring

end LambertDigits.NumberFields.Galois.ActiveSourceModel

#print axioms LambertDigits.NumberFields.Galois.ActiveSourceModel.scaled_antipin_rate_tendsto
#print axioms LambertDigits.NumberFields.Galois.ActiveSourceModel.scaled_S2_majorant_tendsto
