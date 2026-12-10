import LambertDigits.Resonance.CoverageLimits

/-! # Simultaneous geometric bounds for the exchange -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} {S : Scales}

/-- Bounds holding at the same scale in both constructions. -/
structure Good (S : Scales) (d : MultiValueData a) (Y : ℕ) : Prop where
  valid : (S.grid d Y).Valid
  hμ : lambda d.majorantModel Y / 2 ≤ mu d.majorantModel Y
  hv : 0 ≤ vbar d Y
  hsum : mu d.majorantModel Y + (vbar d Y : ℝ) ≤ 2 * lambda d.majorantModel Y
  hlo : S.ε / 2 * sqrt (mu d.majorantModel Y) ≤ S.H d Y
  hhi : (S.H d Y : ℝ) ≤ sqrt (mu d.majorantModel Y)
  htL : 2 * S.t ≤ L0 d.majorantModel Y
  hL : 8 * (S.t : ℝ) * L0 d.majorantModel Y ≤ S.H d Y
  hH : 2 * S.r ≤ S.H d Y
  hsmall : 3 * (S.H d Y : ℝ) + L0 d.majorantModel Y ≤ mu d.majorantModel Y / 2
  hbulk : 6 * (S.H d Y : ℝ) * (S.H d Y + 2 * (L0 d.majorantModel Y : ℝ)) ≤
    7 * mu d.majorantModel Y
  htail : (J d.majorantModel (S.c ^ S.r) Y : ℝ) * (S.c : ℝ) ^ (-(S.H d Y : ℝ)) ≤
    (S.c : ℝ) ^ (-S.k Y)
  hρ : 0 < varrho d.majorantModel Y
  hθ : 0 < S.θ Y
  hθ' : S.θ Y < 1

namespace Valid
variable (h : S.Valid d)
include h

theorem theta_small : ∀ᶠ Y in atTop, S.θ Y < 1 := by
  filter_upwards [h.gain.eventually_const_lt h.log_pos, h.positive,
    h.k_tendsto.eventually_gt_atTop 0] with Y hg hθ hk
  have hpos := (lt_div_iff₀ hk).mp hg
  rw [zero_mul] at hpos
  have h1 : 1 < 1 / S.θ Y := by
    by_contra! hn
    exact hpos.not_ge (Real.log_nonpos (by positivity) hn)
  exact (one_lt_div hθ).mp h1

theorem tail : ∀ᶠ Y in atTop,
    (J d.majorantModel (S.c ^ S.r) Y : ℝ) * (S.c : ℝ) ^ (-(S.H d Y : ℝ)) ≤
      (S.c : ℝ) ^ (-S.k Y) := by
  have hp := h.log_pos
  filter_upwards [J_add_one_le_two_lambda_sq_eventually d.majorantModel h.base,
    h.ν_div_H.eventually_le_const (by positivity : 0 < log (S.c : ℝ) / 6),
    h.step_div_H.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    h.H_tendsto.eventually_gt_atTop 0, (lambda_tendsto d.majorantModel).eventually_ge_atTop 2]
    with Y hJ hn hs hH hl
  have hH' : (0 : ℝ) < S.H d Y := Nat.cast_pos.mpr hH
  have hc : (0 : ℝ) < S.c := by exact_mod_cast (show 0 < S.c by have := h.hc; omega)
  have hl' : 0 < lambda d.majorantModel Y := by linarith
  have hk : S.k Y ≤ (S.H d Y : ℝ) / 2 := by
    have hstep := (div_le_iff₀ hH').mp hs
    have hle : S.k Y ≤ (S.grid d Y).step := le_add_of_nonneg_right (S.grid d Y).width_nonneg
    linarith
  have hn' := (div_le_iff₀ hH').mp hn
  have hm : (J d.majorantModel (S.c ^ S.r) Y : ℝ) ≤ lambda d.majorantModel Y ^ 3 := by
    nlinarith only [hJ, mul_le_mul_of_nonneg_right hl (sq_nonneg (lambda d.majorantModel Y))]
  refine (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hc.le _)).trans ?_
  rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hc,
    show lambda d.majorantModel Y ^ 3 = exp (3 * nu d.majorantModel Y) by
      rw [nu, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hl'],
    ← exp_add, exp_le_exp]
  linarith only [hn', mul_le_mul_of_nonneg_left hk hp.le]

theorem eventually_good : ∀ᶠ Y in atTop, S.Good d Y := by
  have ht : (1 : ℝ) ≤ S.t := by exact_mod_cast h.ht
  have ht' : (0 : ℝ) < S.t := Nat.cast_pos.mpr h.ht
  filter_upwards [h.H_bounds, h.H_tendsto.eventually_ge_atTop 8,
    h.H_tendsto.eventually_ge_atTop (2 * S.r),
    h.k_tendsto.eventually_gt_atTop 0,
    (lambda_tendsto d.majorantModel).eventually_ge_atTop 1, mu_bounds_eventually d.majorantModel,
    vbar_le_lambda d, (L0_tendsto d.majorantModel).eventually_ge_atTop (2 * S.t),
    h.L₀_div_H.eventually_le_const (by positivity : (0 : ℝ) < 1 / (8 * S.t)),
    h.L₀_div_H.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 12),
    h.tail, h.positive, h.theta_small] with Y hH h8 hr hk hl hμ hv hL hL' hL'' hJ hθ hθ'
  have h8' : (8 : ℝ) ≤ S.H d Y := by exact_mod_cast h8
  have hp : (0 : ℝ) < S.H d Y := by linarith
  have hsq : (S.H d Y : ℝ) ^ 2 ≤ mu d.majorantModel Y :=
    (Real.le_sqrt hp.le (mu_nonneg d.majorantModel Y)).mp hH.2
  have hm := mu_nonneg d.majorantModel Y
  have hv' := vbar_nonneg d Y
  have hsum : mu d.majorantModel Y + (vbar d Y : ℝ) ≤ 2 * lambda d.majorantModel Y :=
    by linarith [hμ.2]
  have hL1 := (div_le_iff₀ hp).mp hL''
  have hL2 := (div_le_div_iff₀ hp (by positivity : (0 : ℝ) < 8 * S.t)).mp hL'
  have hρ := varrho_pos d.majorantModel Y
  have hG : 2 * (S.t : ℝ) * lambda d.majorantModel Y ≤ S.guard * lambda d.majorantModel Y :=
    mul_le_mul_of_nonneg_right (by linarith [h.hguard]) (by linarith)
  have hG' : 2 * (S.H d Y : ℝ) ≤ S.guard * lambda d.majorantModel Y := by
    refine le_trans ?_ hG
    have hHl : (S.H d Y : ℝ) ≤ lambda d.majorantModel Y := by nlinarith [hμ.2]
    linarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ lambda d.majorantModel Y)]
  refine ⟨⟨h.hr, h.ht, Nat.cast_pos.mp hp, mul_nonneg ht'.le (add_nonneg hm
    (by exact_mod_cast hv')), hk, mul_pos (mul_pos h.reserve_pos hρ) hp,
    (mul_le_mul_of_nonneg_left hsum ht'.le).trans (by dsimp only [grid]; linarith only [hG]), hG'⟩,
    hμ.1, hv', hsum, hH.1, hH.2, hL, by linarith only [hL2], hr, ?_, ?_, hJ, hρ, hθ, hθ'⟩
  · nlinarith only [hL1, h8', hsq, mul_le_mul_of_nonneg_right h8' hp.le]
  · nlinarith only [hsq, mul_le_mul_of_nonneg_right hL1 hp.le]

end Valid
end LambertDigits.Resonance.Lattice.Scales
