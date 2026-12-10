import LambertDigits.Resonance.SplitScales
import LambertDigits.Normality.Divergence.Exponential.GainFoundations

/-! # Growth of the smaller mean and information per digit -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {a : Fin 2 → ℕ} (d : MultiValueData a) {c r t : ℕ} {δ : ℝ}

theorem minor_tendsto (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) :
    Tendsto (minor d) atTop atTop := by
  apply tendsto_atTop_mono' _ (splitMeans d hδ hm)
  exact ((tendsto_rpow_atTop hδ).comp (lambda_tendsto d.majorantModel)).atTop_div_const
    (by norm_num : (0 : ℝ) < 2)

theorem minor_upper : ∀ᶠ Y in atTop, minor d Y ≤ lambda d.majorantModel Y := by
  filter_upwards [mu_bounds_eventually d.majorantModel] with Y hY
  apply le_trans (min_le_left _ _)
  apply le_trans _ hY.2
  have he := d.sum_classWindowMass (Y : ℝ)
  rw [Fin.sum_univ_two] at he
  exact (le_add_of_nonneg_right (d.classWindowMass_nonneg (Y : ℝ) 1)).trans_eq he

theorem minor_logs (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) :
    ∀ᶠ Y in atTop,
      δ * nu d.majorantModel Y - log 2 ≤ log (minor d Y) ∧
      log (minor d Y) ≤ nu d.majorantModel Y := by
  filter_upwards [splitMeans d hδ hm, minor_upper d,
    (lambda_tendsto d.majorantModel).eventually_gt_atTop 0,
    (minor_tendsto d hδ hm).eventually_gt_atTop 0] with Y hmin hmax hl hm'
  have he := Real.log_le_log (by positivity) (show lambda d.majorantModel Y ^ δ / 2 ≤ minor d Y from hmin)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hl] at he
  exact ⟨he,Real.log_le_log hm' hmax⟩

private theorem gap_identity (hc : 2 ≤ c) (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ)
    (r t : ℕ) : ∀ᶠ Y in atTop,
    (scales d c r t).k Y * log c =
      log (16 * (L0 d.majorantModel Y : ℝ)) + log (minor d Y) / 2 := by
  have hl : 0 < log (c : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < c from hc))
  filter_upwards [(minor_tendsto d hδ hm).eventually_gt_atTop 0,
    (L0_cast_tendsto d.majorantModel).eventually_gt_atTop 0] with Y hm' hL
  simp only [scales, div_mul_cancel₀ _ hl.ne', Real.log_mul (by positivity :
    16 * (L0 d.majorantModel Y : ℝ) ≠ 0) (Real.sqrt_pos.mpr hm').ne', Real.log_sqrt hm'.le]

private theorem log_tolerance :
    Tendsto (fun Y => log (16 * (L0 d.majorantModel Y : ℝ)) / nu d.majorantModel Y)
      atTop (𝓝 0) := by
  have ht := (L0_div_nu_tendsto_zero d.majorantModel).const_mul 16
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [(L0_cast_tendsto d.majorantModel).eventually_ge_atTop 1,
      (nu_tendsto d.majorantModel).eventually_ge_atTop 0] with Y hL hn
    exact div_nonneg (Real.log_nonneg (by linarith)) hn
  · filter_upwards [(nu_tendsto d.majorantModel).eventually_ge_atTop 0] with Y hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Real.log_le_self (by positivity)) hn

theorem gap_lower (hc : 2 ≤ c) (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) (r t : ℕ) :
    ∀ᶠ Y in atTop, δ / (2 * log (c : ℝ)) * nu d.majorantModel Y ≤ (scales d c r t).k Y := by
  have hl : 0 < log (c : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < c from hc))
  filter_upwards [minor_logs d hδ hm, gap_identity d hc hδ hm r t,
    (L0_cast_tendsto d.majorantModel).eventually_ge_atTop 1] with Y hlog he hL
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ 16 * (L0 d.majorantModel Y : ℝ) by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [hlog.1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

theorem gap_upper (hc : 2 ≤ c) (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) (r t : ℕ) :
    ∀ᶠ Y in atTop, (scales d c r t).k Y ≤ 2 / log (c : ℝ) * nu d.majorantModel Y := by
  have hl : 0 < log (c : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < c from hc))
  filter_upwards [minor_logs d hδ hm, gap_identity d hc hδ hm r t,
    (nu_tendsto d.majorantModel).eventually_gt_atTop 0,
    (log_tolerance d).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with Y hlog he hn hL
  have hlt := (div_lt_iff₀ hn).mp hL
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith [hlog.2]

theorem scales_valid (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) : (scales d c r t).Valid d := by
  have hl : 0 < log (c : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < c from hc))
  have hp := fixedRadiusPoissonConstant_pos 4
  have hlow := gap_lower d hc hδ hm r t
  have hhigh := gap_upper d hc hδ hm r t
  have hκ : 0 < δ / (2 * log (c : ℝ)) := by positivity
  have hmin := (minor_tendsto d hδ hm).eventually_gt_atTop 0
  refine ⟨hc,hr,ht,zero_lt_one,le_rfl,le_rfl,hit_pos ht,⟨_,hκ,hlow⟩,
    ⟨_,by positivity,hhigh⟩,?_,?_⟩
  · filter_upwards [hmin] with Y hm'
    exact div_pos (by norm_num) (mul_pos hp (Real.sqrt_pos.mpr hm'))
  have hk : Tendsto (scales d c r t).k atTop atTop :=
    tendsto_atTop_mono' _ hlow ((nu_tendsto d.majorantModel).const_mul_atTop hκ)
  have hzero : Tendsto (fun Y => log (16 * (L0 d.majorantModel Y : ℝ)) /
      (scales d c r t).k Y) atTop (𝓝 0) := by
    have hlim := (log_tolerance d).div_const (δ / (2 * log (c : ℝ)))
    rw [zero_div] at hlim
    apply squeeze_zero' _ _ hlim
    · filter_upwards [(L0_cast_tendsto d.majorantModel).eventually_ge_atTop 1,
        hk.eventually_ge_atTop 0] with Y hL hk'
      exact div_nonneg (Real.log_nonneg (by linarith)) hk'
    · filter_upwards [(L0_cast_tendsto d.majorantModel).eventually_ge_atTop 1, hlow,
        (nu_tendsto d.majorantModel).eventually_gt_atTop 0] with Y hL hlo hn
      rw [div_div, mul_comm (nu d.majorantModel Y)]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (mul_pos hκ hn) hlo
  have hconst : Tendsto (fun Y => (log (fixedRadiusPoissonConstant 4) - log 13) /
      (scales d c r t).k Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hk
  have hlim := (hconst.sub hzero).const_add (log (c : ℝ))
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [gap_identity d hc hδ hm r t, hk.eventually_gt_atTop 0, hmin]
    with Y he hk' hm'
  change _ = log (1 / (13 / (fixedRadiusPoissonConstant 4 * sqrt (minor d Y)))) /
    (scales d c r t).k Y
  rw [one_div, log_inv, log_div (by norm_num) (by positivity),
    log_mul hp.ne' (Real.sqrt_pos.mpr hm').ne', Real.log_sqrt hm'.le]
  field_simp
  linarith

end LambertDigits.Resonance.Lattice.SplitPoisson
