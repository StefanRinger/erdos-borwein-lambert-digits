import LambertDigits.Resonance.CoverageScales

/-! # Heights, gaps and costs on the common arithmetic scale -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} {S : Scales}

theorem vbar_nonneg (d : MultiValueData a) (Y : ℕ) : 0 ≤ vbar d Y :=
  sum_nonneg fun b _ => MembershipParameters.center_nonneg d Y b

theorem vbar_le_lambda (d : MultiValueData a) :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ) ≤ lambda d.majorantModel Y := by
  obtain ⟨p⟩ := AdaptiveParameters.exists_windowPivot d
  simpa only [vbar, Int.cast_sum] using p.sum_center_le_lambda_eventually

theorem valid_profile (d : MultiValueData a) {c r t : ℕ} {ε G hit κ A : ℝ}
    (hc : 2 ≤ c) (hr : 0 < r) (ht : 0 < t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hG : 8 * (t : ℝ) ≤ G) (hhit : 0 < hit) (hκ : 0 < κ) (hA : 0 < A) :
    Valid ⟨c, r, t, ε, G, hit, fun Y => κ * nu d.majorantModel Y,
      fun Y => A / varrho d.majorantModel Y * exp (-(κ * nu d.majorantModel Y) * log c)⟩ d := by
  refine ⟨hc, hr, ht, hε, hε', hG, hhit, ⟨κ, hκ, Eventually.of_forall fun _ => le_rfl⟩,
    ⟨κ, hκ, Eventually.of_forall fun _ => le_rfl⟩, ?_, ?_⟩
  · filter_upwards with Y
    exact mul_pos (div_pos hA (varrho_pos d.majorantModel Y)) (exp_pos _)
  have h : Tendsto (fun Y => log A / nu d.majorantModel Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (nu_tendsto d.majorantModel)
  have hlim := ((h.add (log_inv_varrho_div_nu_tendsto_zero d.majorantModel)).div_const κ).const_sub
    (log (c : ℝ))
  simp only [add_zero, zero_div, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [(nu_tendsto d.majorantModel).eventually_gt_atTop 0] with Y hn
  have hρ := varrho_pos d.majorantModel Y
  rw [one_div, one_div, log_inv, log_inv, log_mul (by positivity) (by positivity),
    log_div hA.ne' hρ.ne', log_exp]
  field_simp
  ring

namespace Valid
variable (h : S.Valid d)
include h

theorem base : 2 ≤ S.c ^ S.r :=
  h.hc.trans (le_self_pow (by have := h.hc; omega) h.hr.ne')

theorem log_pos : 0 < log (S.c : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < S.c from h.hc))

theorem concentration_pos : 0 < S.concentration :=
  div_pos h.hhit (Nat.cast_pos.mpr h.ht)

theorem reserve_pos : 0 < S.reserve :=
  div_pos h.concentration_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr h.hr))

theorem guard_pos : 0 < S.guard :=
  (mul_pos (by norm_num) (Nat.cast_pos.mpr h.ht)).trans_le h.hguard

theorem k_tendsto : Tendsto S.k atTop atTop := by
  obtain ⟨κ, hκ, hk⟩ := h.lower
  exact tendsto_atTop_mono' _ hk ((nu_tendsto d.majorantModel).const_mul_atTop hκ)

theorem H_tendsto : Tendsto (S.H d) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_sqrt_atTop.comp (mu_tendsto d.majorantModel)).const_mul_atTop h.hε)

theorem H_bounds :
    ∀ᶠ Y in atTop, S.ε / 2 * sqrt (mu d.majorantModel Y) ≤ S.H d Y ∧
      (S.H d Y : ℝ) ≤ sqrt (mu d.majorantModel Y) := by
  filter_upwards [h.H_tendsto.eventually_ge_atTop 1] with Y hY
  have hlo : (1 : ℝ) ≤ S.H d Y := by exact_mod_cast hY
  have hn := Real.sqrt_nonneg (mu d.majorantModel Y)
  have h1 : S.ε * sqrt (mu d.majorantModel Y) < (S.H d Y : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨by linarith, ?_⟩
  exact (Nat.floor_le (mul_nonneg h.hε.le hn)).trans (mul_le_of_le_one_left hn h.hε')

theorem div_H_zero (f : ℕ → ℝ) (hf : ∀ᶠ Y in atTop, 0 ≤ f Y)
    (hl : Tendsto (fun Y => f Y / sqrt (lambda d.majorantModel Y)) atTop (𝓝 0)) :
    Tendsto (fun Y => f Y / S.H d Y) atTop (𝓝 0) := by
  have hh := hl.const_mul (4 / S.ε)
  rw [mul_zero] at hh
  refine squeeze_zero' (hf.mono fun Y hY => div_nonneg hY (Nat.cast_nonneg _)) ?_ hh
  filter_upwards [hf, h.H_bounds, mu_bounds_eventually d.majorantModel,
    (lambda_tendsto d.majorantModel).eventually_gt_atTop 0,
    h.H_tendsto.eventually_gt_atTop 0] with Y hfY hH hμ hlambda hY
  have hε := h.hε
  have hH' : (0 : ℝ) < S.H d Y := Nat.cast_pos.mpr hY
  have hs := Real.sqrt_pos.mpr hlambda
  have h1 : sqrt (lambda d.majorantModel Y) ≤ 2 * sqrt (mu d.majorantModel Y) := by
    nlinarith [Real.sq_sqrt hlambda.le, Real.sq_sqrt (mu_nonneg d.majorantModel Y),
      Real.sqrt_nonneg (mu d.majorantModel Y), hμ.1]
  have h2 : S.ε * sqrt (lambda d.majorantModel Y) ≤ 4 * (S.H d Y : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h1 hε.le, hH.1]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h2 hfY]

theorem L₀_div_H :
    Tendsto (fun Y => (L0 d.majorantModel Y : ℝ) / S.H d Y) atTop (𝓝 0) :=
  h.div_H_zero _ (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (L0_div_sqrt_lambda_tendsto_zero d.majorantModel)

theorem ν_div_H :
    Tendsto (fun Y => nu d.majorantModel Y / S.H d Y) atTop (𝓝 0) := by
  refine h.div_H_zero _ ((nu_tendsto d.majorantModel).eventually_ge_atTop 0) ?_
  simpa only [nu, Function.comp_def, Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      (lambda_tendsto d.majorantModel)

theorem step_upper : ∃ A : ℝ, ∀ᶠ Y in atTop,
    0 ≤ (S.grid d Y).step ∧ (S.grid d Y).step ≤ A * nu d.majorantModel Y := by
  obtain ⟨κ, hκ, hu⟩ := h.upper
  refine ⟨κ + (4 * (S.t : ℝ) + 1), ?_⟩
  filter_upwards [hu, h.k_tendsto.eventually_ge_atTop 0,
    (nu_tendsto d.majorantModel).eventually_gt_atTop 0,
    (L0_div_nu_tendsto_zero d.majorantModel).eventually_le_const zero_lt_one] with Y huY hk hn hL
  have hl := (div_le_iff₀ hn).mp hL
  refine ⟨add_nonneg hk (S.grid d Y).width_nonneg, ?_⟩
  rw [add_mul]
  exact add_le_add huY (mul_le_mul_of_nonneg_left (by rw [one_mul] at hl; exact hl)
    (by positivity : (0 : ℝ) ≤ 4 * (S.t : ℝ) + 1))

theorem step_div_H : Tendsto (fun Y => (S.grid d Y).step / S.H d Y) atTop (𝓝 0) := by
  obtain ⟨A, hu⟩ := h.step_upper
  have hl := h.ν_div_H.const_mul A
  rw [mul_zero] at hl
  refine squeeze_zero' (hu.mono fun Y hY => div_nonneg hY.1 (Nat.cast_nonneg _)) ?_ hl
  filter_upwards [hu] with Y hY
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hY.2 (Nat.cast_nonneg _)

theorem ρ_mul_H : Tendsto (fun Y => varrho d.majorantModel Y * S.H d Y) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (varrho_mul_L0_tendsto d.majorantModel)
  filter_upwards [h.L₀_div_H.eventually_le_const zero_lt_one,
    h.H_tendsto.eventually_gt_atTop 0] with Y hL hH
  exact mul_le_mul_of_nonneg_left ((div_le_one (Nat.cast_pos.mpr hH)).mp hL)
    (varrho_pos d.majorantModel Y).le

theorem H_div_ell :
    Tendsto (fun Y => (S.H d Y : ℝ) / ell d.majorantModel Y) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (cellH_div_ell_tendsto_zero d.majorantModel)
  filter_upwards with Y
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_of_le_one_left
    (Real.sqrt_nonneg (mu d.majorantModel Y)) h.hε'))

end Valid
end LambertDigits.Resonance.Lattice.Scales
