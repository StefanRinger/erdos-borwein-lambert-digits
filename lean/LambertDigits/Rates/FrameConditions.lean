import LambertDigits.Rates.FrameDeficit
import LambertDigits.Rates.FrameUniformWords

/-!
# Literal numerical conditions of the quantitative frame

These adapters identify the paper's small boundary hypothesis with the
sample-size conditions used internally, and record positivity of the
explicit error budget.
-/

noncomputable section
open Real LambertDigits.Foundations.Entropy

namespace LambertDigits.Rates

/-- The boundary hypothesis implies all actual
sample-size hypotheses of the entropy assembly. -/
theorem frame_sample_large {Θ : Type*} (S : FrameworkScale Θ)
    (hD : 0 < S.D) {Y : ℝ} (hY : 1 ≤ Y)
    (hη : positionsError S Y ≤ 1 / 2) :
    2 ≤ Y ∧ 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y := by
  have hDr : (0 : ℝ) < S.D := by exact_mod_cast hD
  have hN : 0 < S.N Y := mul_pos hDr (by linarith)
  have hQ : (0 : ℝ) < frameworkModulus S.D := by
    exact_mod_cast framework_modulus_pos S.D
  have h := (div_le_iff₀ hN).mp hη
  constructor
  · have hh : (2 : ℝ) * S.D ≤ Y * S.D := by
      dsimp only [positionsError, FrameworkScale.N] at h
      nlinarith
    nlinarith
  · change 2 * (frameworkModulus S.D : ℝ) ≤ S.D * Y
    dsimp only [positionsError, FrameworkScale.N] at h
    nlinarith

/-- Nonnegative error terms give the lower bound used in the uniform
single-word argument. -/
theorem frameError_lower {Θ : Type*} (S : FrameworkScale Θ) {B : ℕ}
    (hB : 2 ≤ B) {Y δ εW εR εG : ℝ}
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (hW : 0 ≤ εW) (hR : 0 ≤ εR) (hG : 0 ≤ εG) :
    2 / (S.ell : ℝ) ≤ frameError S B Y δ εW εR εG := by
  have hpos : 0 ≤ positionsError S Y := by
    unfold positionsError FrameworkScale.N
    positivity
  unfold frameError
  have hh := mul_nonneg (by positivity : 0 ≤ εG + δ + positionsError S Y)
    (digit_entropy_pos hB).le
  linarith

theorem frameError_pos {Θ : Type*} (S : FrameworkScale Θ) {B : ℕ}
    (hB : 2 ≤ B) (hell : 0 < S.ell) {Y δ εW εR εG : ℝ}
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (hW : 0 ≤ εW) (hR : 0 ≤ εR) (hG : 0 ≤ εG) :
    0 < frameError S B Y δ εW εR εG := by
  exact (div_pos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hell)).trans_le
    (frameError_lower S hB hY hδ hW hR hG)

#print axioms frame_sample_large
#print axioms frameError_lower

end LambertDigits.Rates
