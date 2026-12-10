import LambertDigits.PrimeInputs.LargeHeightMellinEuler
import LambertDigits.PrimeInputs.LargeHeightUnsmoothing

/-! # The exact Mellin identity for the difference of two smoothed endpoints -/

noncomputable section
open MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The Euler logarithm is continuous on every positive Mellin line. -/
theorem continuous_eulerLog_mellin_line {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun v : ℝ =>
      eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)) := by
  apply (eulerLog_differentiableOn χ).continuousOn.comp_continuous
    (show Continuous (fun v : ℝ =>
      1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I) by fun_prop)
  intro v
  change 1 < (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I).re
  simpa using hσ

/-- Absolute integrability of the right Mellin integrand. -/
theorem integrable_eulerLog_mellin_line {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY : 0 < Y) :
    Integrable (fun v : ℝ => (Y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) *
      Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
      eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)) := by
  have hΓ := Gamma_verticalIntegrable_of_pos_le_one hσ hσ1
  have hpow : Continuous (fun v : ℝ =>
      (Y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne')]
    fun_prop
  have hf := hpow.mul (continuous_eulerLog_mellin_line χ t hσ)
  have hint := hΓ.bdd_mul (c := Y ^ σ * (1 + 1 / σ)) hf.aestronglyMeasurable (by
    filter_upwards [] with v
    dsimp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
    have hs : 1 < (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I).re :=
      by simpa using hσ
    have hbound := norm_eulerLog_le χ hs
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, add_sub_cancel_left] at hbound ⊢
    exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hY.le _))
  apply hint.congr
  filter_upwards [] with v
  dsimp only [Pi.mul_apply]
  ring

/-- The already combined block integrand is also absolutely integrable. -/
theorem integrable_eulerLog_mellin_block {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) :
    Integrable (fun v : ℝ =>
      ((Y₁ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) -
        (Y₀ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I)) *
      Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
      eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)) := by
  apply ((integrable_eulerLog_mellin_line χ t hσ hσ1 hY₁).sub
    (integrable_eulerLog_mellin_line χ t hσ hσ1 hY₀)).congr
  filter_upwards [] with v
  dsimp only [Pi.sub_apply]
  ring

/-- The block needed for contour shifting, with factor Y₁^s−Y₀^s
inside the same absolutely convergent integral. -/
theorem expEulerBlock_eq_mellin_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) :
    (∑' n : ℕ, logEulerCoeff χ t n *
      ((expTruncation Y₁ n - expTruncation Y₀ n : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ,
          ((Y₁ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) -
            (Y₀ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I)) *
          Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
          eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)) := by
  have hsum₀ := summable_weighted_exp_truncation
    (logEulerCoeff χ t) (norm_log_euler_coeff_le χ t) hY₀
  have hsum₁ := summable_weighted_exp_truncation
    (logEulerCoeff χ t) (norm_log_euler_coeff_le χ t) hY₁
  simp_rw [Complex.ofReal_sub, mul_sub]
  rw [hsum₁.tsum_sub hsum₀]
  simp only [expTruncation]
  rw [expEulerSum_eq_mellin_integral χ t hσ hσ1 hY₁,
    expEulerSum_eq_mellin_integral χ t hσ hσ1 hY₀, ← mul_sub,
    ← integral_sub (integrable_eulerLog_mellin_line χ t hσ hσ1 hY₁)
      (integrable_eulerLog_mellin_line χ t hσ hσ1 hY₀)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  ring

#print axioms integrable_eulerLog_mellin_line
#print axioms expEulerBlock_eq_mellin_integral

end LambertDigits.PrimeInputs
