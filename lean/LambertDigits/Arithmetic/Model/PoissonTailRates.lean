import LambertDigits.Arithmetic.Model.ParameterRatios
import LambertDigits.Arithmetic.Model.ParameterBounds

/-! # The central Poisson-tail threshold at the concrete parameters -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.PaperParameter

theorem w_div_lambda_tendsto :
    Tendsto (fun Y => (w Y : ℝ) / lambda Y) atTop (𝓝 0) := by
  have hn : Tendsto (fun Y => nu Y ^ 2 / lambda Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_def, nu] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp lambda_tendsto
  have hh := w_div_nu_sq_tendsto.mul hn
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
  have hn0 : nu Y ≠ 0 := hnu.ne'
  field_simp

def poissonTailCut (Y : ℝ) : ℕ := x0 Y - 2 * w Y

def poissonTailRate (Y : ℝ) : ℝ :=
  Real.exp (poissonMean Y) / (2 : ℝ) ^ poissonTailCut Y

theorem poissonTailRate_nonneg (Y : ℝ) : 0 ≤ poissonTailRate Y := by
  unfold poissonTailRate
  positivity

theorem eventually_poissonTailCut_lower :
    ∀ᶠ Y : ℝ in atTop,
      2 * w Y ≤ x0 Y ∧ 8 * lambda Y ≤ (poissonTailCut Y : ℝ) := by
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    w_div_lambda_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 4))]
    with Y hlam hw
  have hwbound : (w Y : ℝ) ≤ 4 * lambda Y := (div_le_iff₀ hlam).mp hw
  have hx : 16 * lambda Y ≤ (x0 Y : ℝ) := by
    simpa only [x0, K, Nat.cast_ofNat] using Nat.le_ceil (16 * lambda Y)
  have hsmall : 2 * w Y ≤ x0 Y := by
    have hh : 2 * (w Y : ℝ) ≤ (x0 Y : ℝ) := by linarith
    exact_mod_cast hh
  refine ⟨hsmall, ?_⟩
  rw [poissonTailCut, Nat.cast_sub hsmall, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem eventually_poissonTailRate_le :
    ∀ᶠ Y : ℝ in atTop, poissonTailRate Y ≤ Real.exp (-(2 * lambda Y)) := by
  have hmu := (tendsto_order.mp poisson_mean_div_lambda_tendsto).2 2 (by norm_num)
  filter_upwards [eventually_poissonTailCut_lower, hmu,
    lambda_tendsto.eventually_gt_atTop 0] with Y hcut hmuY hlam
  have hmul : poissonMean Y ≤ 2 * lambda Y := (div_le_iff₀ hlam).mp hmuY.le
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hcut0 : (0 : ℝ) ≤ poissonTailCut Y := Nat.cast_nonneg _
  have hlogmul := mul_le_mul_of_nonneg_left hlog hcut0
  have hpow : (2 : ℝ) ^ poissonTailCut Y =
      Real.exp ((poissonTailCut Y : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  unfold poissonTailRate
  rw [hpow, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith [hcut.2]

theorem poissonTailRate_tendsto : Tendsto poissonTailRate atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y => Real.exp (-(2 * lambda Y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact squeeze_zero' (Filter.Eventually.of_forall poissonTailRate_nonneg)
    eventually_poissonTailRate_le hmajor

theorem poisson_tail_parameter_threshold :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      2 * w Y ≤ x0 Y ∧ 8 * lambda Y ≤ (poissonTailCut Y : ℝ) := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp eventually_poissonTailCut_lower
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms poissonTailRate_tendsto

end LambertDigits.Arithmetic.Model.PaperParameter
