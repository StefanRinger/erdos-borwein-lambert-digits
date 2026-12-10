import LambertDigits.MultiValue.Model.Exponential.MembershipBound

/-! # The two coverage normalizations of the true membership loss

the logarithmic gain can use any positive
block step bounded by a fixed multiple of the total active logarithm.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.MembershipParameters

variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- the loss remains negligible after the
roughness probability and a full logarithmic factor are applied.
-/
theorem memberOutBound_mul_varrho_nu_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => memberOutBound d C Y * varrho d Y * nu d Y)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 4 * (memberOutBound d C Y / varrho d Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (memberOutBound_div_varrho_tendsto_zero d hC).const_mul 4
  apply squeeze_zero' _ _ hu
  · filter_upwards [memberOutBound_nonneg_eventually d hC,
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_tendsto d.majorantModel).eventually_ge_atTop 0]
      with Y hf hnu
    exact mul_nonneg (mul_nonneg hf
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y).le) hnu
  · filter_upwards [memberOutBound_nonneg_eventually d hC,
      LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_bounds_eventually d.majorantModel,
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_tendsto d.majorantModel).eventually_gt_atTop 0]
      with Y hf hr hnu
    have hρ := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
    change 0 < varrho d Y at hρ
    change 0 < nu d Y at hnu
    have hs := Real.sqrt_pos.mpr hnu
    have hprod : varrho d Y * sqrt (nu d Y) ≤ 2 := (le_div_iff₀ hs).mp hr.2
    have hsq := pow_le_pow_left₀ (mul_nonneg hρ.le hs.le) hprod 2
    rw [mul_pow, sq_sqrt hnu.le] at hsq
    norm_num at hsq
    calc
      _ = (memberOutBound d C Y / varrho d Y) *
          ((varrho d Y)^2 * nu d Y) := by field_simp
      _ ≤ (memberOutBound d C Y / varrho d Y) * 4 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hf hρ.le)
      _ = _ := by ring

/-- any genuine adaptive block step of
logarithmic size has negligible membership loss in the gain normalization.
-/
theorem memberOutBound_mul_varrho_step_tendsto_zero {C M : ℝ} (hC : 0 ≤ C)
    (step : ℕ → ℝ) (hstep : ∀ᶠ Y in atTop, 0 ≤ step Y ∧ step Y ≤ M * nu d Y) :
    Tendsto (fun Y => memberOutBound d C Y * varrho d Y * step Y)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => M * (memberOutBound d C Y * varrho d Y * nu d Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (memberOutBound_mul_varrho_nu_tendsto_zero d hC).const_mul M
  apply squeeze_zero' _ _ hu
  · filter_upwards [memberOutBound_nonneg_eventually d hC, hstep] with Y hf hs
    exact mul_nonneg (mul_nonneg hf
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y).le) hs.1
  · filter_upwards [memberOutBound_nonneg_eventually d hC, hstep] with Y hf hs
    calc
      _ ≤ (memberOutBound d C Y * varrho d Y) * (M * nu d Y) :=
        mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hf
          (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y).le)
      _ = _ := by ring

/-- all actual centers together are already
negligible relative to the total active mass.
-/
theorem sum_center_div_activeMass_tendsto_zero :
    Tendsto (fun Y => (∑ b : Fin rank, (center d Y b : ℝ)) /
      d.activeMass (Y : ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => (6 * rank : ℝ) * (nu d Y / d.activeMass (Y : ℝ)))
      atTop (𝓝 0) := by
    have hbase := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_div_lambda_tendsto_zero
      d.majorantModel
    change Tendsto (fun Y => nu d Y / d.activeMass (Y : ℝ)) atTop (𝓝 0) at hbase
    simpa only [mul_zero] using
      hbase.const_mul (6 * rank : ℝ)
  have hnonneg : ∀ Y : ℕ,
      0 ≤ (∑ b : Fin rank, (center d Y b : ℝ)) / d.activeMass (Y : ℝ) := by
    intro Y
    apply div_nonneg
    · apply sum_nonneg
      intro b _
      exact_mod_cast center_nonneg d Y b
    · exact (by norm_num : (0 : ℝ) ≤ 2).trans (d.activeMass_ge_two (Y : ℝ))
  apply squeeze_zero' (Eventually.of_forall hnonneg) _ hu
  filter_upwards [sum_center_le_six_rank_nu_eventually d] with Y hY
  have hh := div_le_div_of_nonneg_right hY
    (show 0 ≤ d.activeMass (Y : ℝ) from (by norm_num : (0 : ℝ) ≤ 2).trans
      (d.activeMass_ge_two (Y : ℝ)))
  convert hh using 1 <;> ring

end LambertDigits.MultiValue.Model.Exponential.MembershipParameters
