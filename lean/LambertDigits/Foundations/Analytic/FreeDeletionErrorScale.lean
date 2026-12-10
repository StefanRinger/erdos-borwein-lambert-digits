import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.DeletionErrorScale

/-! Absorb all four positive-cost comparisons over the complete finite catalog. -/
open Filter
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the full catalog comparison error
is negligible without discarding any padding or tuple term.
-/
theorem freeDeletionComparisonError (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ b d q S V : ℝ,
      0 ≤ b → 0 ≤ d → 0 ≤ q →
      b ≤ Real.exp (C * Real.log L) → d ≤ Real.exp (2 * L) →
      q ≤ Real.exp (100 * L ^ 2) → 1 ≤ S → 1 ≤ V →
      (4 * b * d * q * Real.exp (-(L ^ 9))) / (S * V) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.eventually_deletion_comparison_error
    (C + 1) (by linarith), eventually_ge_atTop (2 : ℝ)] with L hb hL
  intro b d q S V hb0 hd0 hq0 hbin hd hq hS hV
  have hbin' : 2 * b ≤ Real.exp ((C + 1) * Real.log L) := by
    rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by linarith : 0 < L)]
    nlinarith [Real.exp_pos (C * Real.log L)]
  have hh := hb (2 * b) d q S V (by positivity) hd0 hq0 hbin' hd hq hS hV
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by nlinarith)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [mul_nonneg hb0 hd0, mul_nonneg (mul_nonneg hb0 hd0) hq0,
    mul_nonneg hb0 (Real.exp_pos (101 * L)).le]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionComparisonError
