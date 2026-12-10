import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.RoughShiftBoundary
noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
/-- Paper: as:directed, the block translations 0,...,M-1.
-/
noncomputable def zeroTranslatedPrefixAverage (u : ℕ → ℂ) (Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D, positivePrefix (fun n => u (n + m)) Y

/-- Paper: as:directed, the source-end error for the exact blocks t+1,...,t+M.
-/
theorem zeroTranslatedPrefixAverageError (u : ℕ → ℂ) (Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖zeroTranslatedPrefixAverage u Y D - positivePrefix u Y‖ ≤ 2 * D * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : zeroTranslatedPrefixAverage u Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D,
        (positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y) := by
    simp only [zeroTranslatedPrefixAverage, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ Finset.range D,
        ‖positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ Finset.range D, (2 * D * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply Finset.sum_le_sum
      intro m hm
      apply (norm_positivePrefix_translate_sub_le u Y m B hu).trans
      have hmD : (m : ℝ) ≤ D := by
        exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Paper: as:directed, normalized zero-based block translation.
-/
theorem zeroNormalizedTranslationError (u : ℕ → ℂ) (Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(zeroTranslatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (zeroTranslatedPrefixAverageError u Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.zeroTranslatedPrefixAverageError
#print axioms LambertDigits.Foundations.Analytic.zeroNormalizedTranslationError
