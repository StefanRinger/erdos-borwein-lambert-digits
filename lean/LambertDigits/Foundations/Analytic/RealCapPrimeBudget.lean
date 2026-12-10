import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PrimeCountingDensity
import Mathlib.NumberTheory.Chebyshev

/-! An explicit prime-count budget, strong
 enough for the literal O(|T|/log D) capped-coordinate term in F.3. -/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the actual small-prime coordinate count has an explicit logarithmic budget. -/
theorem smallPrimeCountLogBudget {D : ℕ} (hD : 2 ≤ D) :
    ((smallPrimeWindow D).card : ℝ) / D ≤ (2 * log 4 + 2) / log (D : ℝ) := by
  have hDr : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hD0 : (0 : ℝ) < D := by linarith
  have hlog : 0 < log (D : ℝ) := log_pos hDr
  have hsqrt : 0 < sqrt (D : ℝ) := sqrt_pos.mpr hD0
  have hp := Chebyshev.pi_le_log4_mul_div hDr
  rw [Nat.floor_natCast, log_sqrt hD0.le] at hp
  have hs := log_le_sub_one_of_pos hsqrt
  rw [log_sqrt hD0.le] at hs
  have hl : log (D : ℝ) ≤ 2 * sqrt (D : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_right hl hsqrt.le
  have hroot : sqrt (D : ℝ) ≤ 2 * (D : ℝ) / log (D : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith [sq_sqrt hD0.le]
  rw [smallPrimeWindow_card_eq_primeCounting]
  apply (div_le_iff₀ hD0).mpr
  calc
    (Nat.primeCounting D : ℝ) ≤ log 4 * (D : ℝ) / (log (D : ℝ) / 2) + sqrt (D : ℝ) := hp
    _ ≤ log 4 * (D : ℝ) / (log (D : ℝ) / 2) + 2 * (D : ℝ) / log (D : ℝ) :=
      add_le_add le_rfl hroot
    _ = ((2 * log 4 + 2) / log (D : ℝ)) * D := by
      field_simp
      <;> ring

end LambertDigits.Foundations.Analytic
