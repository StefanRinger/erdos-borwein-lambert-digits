import LambertDigits.Rates.WordCutoff

/-! # The cubic entropy scale for uniform single-word estimates -/

noncomputable section
open Real

namespace LambertDigits.Rates

/-- Reciprocal cubic root of a positive entropy budget. -/
def inverseEntropyScale (E : ℝ) : ℝ := E ^ (-(1 : ℝ) / 3)

theorem inverseEntropyScale_pos {E : ℝ} (hE : 0 < E) :
    0 < inverseEntropyScale E := rpow_pos_of_pos hE _

/-- The scale has the exact reciprocal cubic identity. -/
theorem inverseEntropyScale_cube {E : ℝ} (hE : 0 < E) :
    inverseEntropyScale E ^ 3 = E⁻¹ := by
  rw [inverseEntropyScale, ← rpow_natCast, ← rpow_mul hE.le]
  norm_num [rpow_neg_one]

/-- The displayed error is precisely the cubic root of the entropy budget. -/
theorem one_div_inverseEntropyScale {E : ℝ} (hE : 0 < E) :
    1 / inverseEntropyScale E = E ^ ((1 : ℝ) / 3) := by
  rw [inverseEntropyScale, neg_div, rpow_neg hE.le]
  simp

/-- The small-budget cutoff in the corrected single-word estimate. -/
theorem six_le_inverseEntropyScale {E : ℝ} (hE : 0 < E) (hsmall : E ≤ 1 / 216) :
    6 ≤ inverseEntropyScale E := by
  have hu := inverseEntropyScale_pos hE
  have hc := inverseEntropyScale_cube hE
  have hinv : (216 : ℝ) ≤ E⁻¹ := by
    have h := (le_div_iff₀ hE).2 (show (216 : ℝ) * E ≤ 1 by linarith)
    simpa only [one_div] using h
  nlinarith [sq_nonneg (inverseEntropyScale E - 6)]

/-- The framework's `2/ell` term keeps the logarithmic cutoff inside the
range in which the full-block mixture is available. -/
theorem inverseEntropyScale_block_bound {E : ℝ} {ell : ℕ}
    (hE : 0 < E) (hell : 0 < ell) (hlower : 2 / (ell : ℝ) ≤ E) :
    2 * inverseEntropyScale E ^ 3 ≤ ell := by
  rw [inverseEntropyScale_cube hE]
  have hell0 : (0 : ℝ) < ell := by exact_mod_cast hell
  have hh := (div_le_iff₀ hell0).1 hlower
  have hdiv := (div_le_iff₀ hE).2 (show (2 : ℝ) ≤ (ell : ℝ) * E by nlinarith)
  simpa only [div_eq_mul_inv] using hdiv

/-- Both cutoff conditions from the displayed entropy-budget hypotheses. -/
theorem entropy_wordCutoff_bounds {E : ℝ} {B ell : ℕ}
    (hB : 2 ≤ B) (hE : 0 < E) (hsmall : E ≤ 1 / 216)
    (hell : 0 < ell) (hlower : 2 / (ell : ℝ) ≤ E) :
    0 < wordCutoff B (inverseEntropyScale E) ∧
      (wordCutoff B (inverseEntropyScale E) : ℝ) ≤ inverseEntropyScale E ∧
      2 * wordCutoff B (inverseEntropyScale E) ≤ ell ∧
      1 / (B : ℝ) ^ wordCutoff B (inverseEntropyScale E) ≤ E ^ ((1 : ℝ) / 3) := by
  have hu6 := six_le_inverseEntropyScale hE hsmall
  have hu2 : 2 ≤ inverseEntropyScale E := by linarith
  have hbounds := wordCutoff_bounds hB hu2
  refine ⟨hbounds.1, hbounds.2, wordCutoff_le_half_block hB hu2
    (inverseEntropyScale_block_bound hE hell hlower), ?_⟩
  rw [← one_div_inverseEntropyScale hE]
  exact wordCutoff_mass_le hB (inverseEntropyScale_pos hE)

#print axioms inverseEntropyScale_cube
#print axioms six_le_inverseEntropyScale
#print axioms entropy_wordCutoff_bounds

end LambertDigits.Rates
