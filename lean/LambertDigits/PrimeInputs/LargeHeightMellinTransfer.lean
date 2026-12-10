import LambertDigits.PrimeInputs.LargeHeightMellinTail
import LambertDigits.PrimeInputs.LargeHeightTransfer

/-!
# A quantitative bridge from the finite Mellin integral to the prime block

Mellin inversion, truncation of the right line, removal of smoothing
and removal of higher prime powers are assembled here without further
assumptions. The finite integrand still to be estimated separately is
written out fully in the theorem statement.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The block definition already used in removing smoothing is exactly
the entire right Mellin integral. -/
theorem smoothed_euler_block_eq_mellin {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) :
    smoothedEulerBlock χ t Y₀ Y₁ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, mellinBlockIntegrand χ t σ Y₀ Y₁ v) := by
  simpa only [smoothedEulerBlock, mellinBlockIntegrand] using
    expEulerBlock_eq_mellin_integral χ t hσ hσ1 hY₀ hY₁

/-- The finite integral part and a precisely defined tail error. -/
theorem norm_smoothed_euler_block_le_mellin_interval {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t T : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) :
    ‖smoothedEulerBlock χ t Y₀ Y₁‖ ≤
      (1 / (2 * Real.pi)) *
        (‖∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v‖ +
          mellinBlockTailError χ t σ Y₀ Y₁ T) := by
  have hC : 0 ≤ 1 / (2 * Real.pi) := by positivity
  rw [smoothed_euler_block_eq_mellin χ t hσ hσ1 hY₀ hY₁,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold mellinBlockTailError
  calc
    _ = ‖(∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v) +
        ((∫ v : ℝ, mellinBlockIntegrand χ t σ Y₀ Y₁ v) -
          (∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _

/-- The fully established reduction of the prime-block bound to the finite
contour part and the likewise established right tail. -/
theorem norm_prime_block_sum_le_mellin_interval {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t T : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 1 ≤ Y₀) (hY : Y₀ ≤ Y₁) :
    ‖primeBlockSum χ t Y₀ Y₁‖ ≤
      (1 / (2 * Real.pi)) *
        (‖∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v‖ +
          mellinBlockTailError χ t σ Y₀ Y₁ T) +
      6 + primePowerConstant := by
  have hY₀pos : 0 < Y₀ := zero_lt_one.trans_le hY₀
  have hY₁pos : 0 < Y₁ := hY₀pos.trans_le hY
  have hfirst := norm_prime_block_sum_le_smoothed_euler_block χ t hY₀ hY
  have hsecond := norm_smoothed_euler_block_le_mellin_interval χ t T hσ hσ1 hY₀pos hY₁pos
  linarith

/-- A convenient form for the final combination of contour boundaries. -/
theorem norm_prime_block_sum_le_of_mellin_bounds {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t T : ℝ) {σ Y₀ Y₁ B E : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 1 ≤ Y₀) (hY : Y₀ ≤ Y₁)
    (hfinite : ‖∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v‖ ≤ B)
    (htail : mellinBlockTailError χ t σ Y₀ Y₁ T ≤ E) :
    ‖primeBlockSum χ t Y₀ Y₁‖ ≤ (1 / (2 * Real.pi)) * (B + E) +
      6 + primePowerConstant := by
  apply (norm_prime_block_sum_le_mellin_interval χ t T hσ hσ1 hY₀ hY).trans
  gcongr

#print axioms smoothed_euler_block_eq_mellin
#print axioms norm_prime_block_sum_le_of_mellin_bounds

end LambertDigits.PrimeInputs
