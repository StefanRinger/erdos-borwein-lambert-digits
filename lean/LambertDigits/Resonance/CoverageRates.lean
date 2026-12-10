import LambertDigits.Resonance.CoverageNormalized

/-! # Asymptotic information gain of the lattice grid -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} {S : Scales}

def lower (S : Scales) (d : MultiValueData a) (A : ℝ) (Y : ℕ) : ℝ :=
  (S.grid d Y).lower (ell d.majorantModel Y) S.concentration S.reserve
    (varrho d.majorantModel Y) (MembershipParameters.memberOutBound d A Y) *
    (log (1 / S.θ Y) / ((S.grid d Y).step * log S.c))

namespace Valid
variable (h : S.Valid d)
include h

theorem fraction :
    Tendsto (fun Y => (S.grid d Y).fraction (ell d.majorantModel Y)) atTop (𝓝 1) := by
  have hg : 0 < S.guard := h.guard_pos
  have hG : Tendsto (fun Y => 2 * (S.guard * lambda d.majorantModel Y) /
      (ell d.majorantModel Y : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      ((lambda_div_ell_tendsto_zero d.majorantModel).const_mul S.guard).const_mul 2
  have hh := full_bottom_fraction_tendsto_one (fun _ => (S.r : ℝ))
    (fun Y => 2 * (S.guard * lambda d.majorantModel Y)) (fun Y => (S.grid d Y).step)
    (ell d.majorantModel) (S.H d) (Nat.cast_pos.mpr h.hr) (Eventually.of_forall fun _ => le_rfl)
    (((lambda_tendsto d.majorantModel).eventually_ge_atTop 0).mono (fun _ hl => by positivity))
    ((ell_tendsto d.majorantModel).eventually_gt_atTop 0)
    (h.H_tendsto.eventually_gt_atTop 0)
    (h.eventually_good.mono fun _ hy => Grid.step_pos _ hy.valid)
    hG h.H_div_ell h.step_div_H
  simp only [Grid.fraction, Grid.cells_card]
  exact hh

theorem L₀_div_k :
    Tendsto (fun Y => (L0 d.majorantModel Y : ℝ) / S.k Y) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hk⟩ := h.lower
  have hu := (L0_div_nu_tendsto_zero d.majorantModel).div_const κ
  rw [zero_div] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [h.k_tendsto.eventually_ge_atTop 0] with Y hy
    exact div_nonneg (Nat.cast_nonneg _) hy
  · filter_upwards [(nu_tendsto d.majorantModel).eventually_gt_atTop 0, hk] with Y hn hk
    rw [← div_mul_eq_div_div, mul_comm (nu d.majorantModel Y) κ]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hκ hn) hk

theorem score_factor :
    Tendsto (fun Y => log (1 / S.θ Y) / ((S.grid d Y).step * log S.c)) atTop (𝓝 1) := by
  have hstep := (h.L₀_div_k.const_mul (4 * (S.t : ℝ) + 1)).const_add 1
  rw [mul_zero, add_zero] at hstep
  have hh := h.gain.div (hstep.mul_const (log S.c))
    (by rw [one_mul]; exact h.log_pos.ne')
  rw [one_mul, div_self h.log_pos.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [h.k_tendsto.eventually_gt_atTop 0] with Y hk
  dsimp only [Pi.div_apply, Grid.step, Grid.width, grid]
  field_simp

theorem lower_tendsto {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (S.lower d A) atTop (𝓝 1) := by
  have he := fullCoverageModelLoss_tendsto_zero (varrho d.majorantModel)
    (fun Y => (S.H d Y : ℝ)) (fun Y => (L0 d.majorantModel Y : ℝ))
    (Nat.cast_pos.mpr h.hr) h.concentration_pos h.ρ_mul_H
    (varrho_mul_L0_tendsto d.majorantModel)
  obtain ⟨M, hM⟩ := h.step_upper
  have hm := fullCoverageMaskLoss_tendsto_zero (MembershipParameters.memberOutBound d A)
    (varrho d.majorantModel) (fun Y => (S.grid d Y).step) S.reserve
    (MembershipParameters.memberOutBound_mul_varrho_step_tendsto_zero d hA _ hM)
    (MembershipParameters.memberOutBound_tendsto_zero d hA)
  have hh := ((h.fraction.mul (he.const_sub 1)).sub (hm.div_const (S.r : ℝ))).mul h.score_factor
  simp only [sub_zero, mul_one, zero_div] at hh
  exact hh

end Valid
end LambertDigits.Resonance.Lattice.Scales
