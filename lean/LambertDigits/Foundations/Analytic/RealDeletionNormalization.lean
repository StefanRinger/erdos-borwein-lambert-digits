import LambertDigits.Foundations.Analytic.PaperFreeDeletionExpression

/-! Real source normalization for the sum of complex bin differences. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the original real denominator
causes no extra loss when the two terms use the same actual source.
-/
theorem realDeletionPrefixNormLeFloor (F G : ℕ → ℂ) (T : ℝ) (hT : 0 < T) :
    ‖positivePrefix F ⌊T⌋₊ / (T : ℂ) - positivePrefix G ⌊T⌋₊ / (T : ℂ)‖ ≤
    ‖positivePrefix F ⌊T⌋₊ / (⌊T⌋₊ : ℂ) - positivePrefix G ⌊T⌋₊ / (⌊T⌋₊ : ℂ)‖ := by
  rw [(paperFreeRealNormalization F T hT).1, (paperFreeRealNormalization G T hT).1,
    ← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (paperFreeRealNormalization F T hT).2

/-- Paper: as:deletion, source normalization preserves
the sum of the individual complex bin norms over arbitrary real T_j.
-/
theorem realDeletionBinNormsLeFloor (bins : Finset ℤ) (F G : ℤ → ℕ → ℂ)
    (T : ℤ → ℝ) (hT : ∀ j ∈ bins, 0 < T j) :
    (∑ j ∈ bins, ‖positivePrefix (F j) ⌊T j⌋₊ / (T j : ℂ) -
      positivePrefix (G j) ⌊T j⌋₊ / (T j : ℂ)‖) ≤
    (∑ j ∈ bins, ‖positivePrefix (F j) ⌊T j⌋₊ / (⌊T j⌋₊ : ℂ) -
      positivePrefix (G j) ⌊T j⌋₊ / (⌊T j⌋₊ : ℂ)‖) := by
  exact sum_le_sum (fun j hj => realDeletionPrefixNormLeFloor (F j) (G j) (T j) (hT j hj))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realDeletionPrefixNormLeFloor
#print axioms LambertDigits.Foundations.Analytic.realDeletionBinNormsLeFloor
