import LambertDigits.Rates.GoodDilation
import LambertDigits.Rates.ShortEntropy

/-!
# Optimizing the finite entropy frame

The square-root choice of the dilation window optimizes the entropy deficit.
The entropy budget is positive, as it is for the explicit error budgets.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Rates

/-- The entropy estimate with constant `12`. -/
theorem frame_short_deficit {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B r : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) (hr : 0 < r)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ logb 2 B / 36)
    (hYell : 4 * (S.ell : ℝ) ≤ Y)
    (hYsqrt : 2 * sqrt (logb 2 B / E) ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E) :
    entropyDeficit a B r Y ≤ 12 * sqrt (E / logb 2 B) + 2 * (r : ℝ) / S.ell +
      2 / ((S.ell : ℝ) * logb 2 B) + 4 * (S.ell : ℝ) / Y +
      2 * binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B) := by
  have hb := digit_entropy_pos hB
  let θ := sqrt (E / logb 2 B)
  have hθ : 0 < θ := sqrt_pos.mpr (div_pos hE hb)
  have hθmax : θ ≤ 1 / 6 := by
    apply (sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ hb).mpr
    nlinarith
  have hYnear : 2 / θ ≤ Y := by
    have heq : logb 2 B / E = (E / logb 2 B)⁻¹ := by field_simp
    rw [heq, sqrt_inv] at hYsqrt
    simpa only [θ, div_eq_mul_inv] using hYsqrt
  have hlong := frame_long_deficit S hB ha hD hell hθ hθmax hYnear hmean
  have hsq : θ ^ 2 = E / logb 2 B := sq_sqrt (div_pos hE hb).le
  have hsq' : θ ^ 2 * logb 2 B = E := (eq_div_iff hb.ne').mp hsq
  have heq : 3 * E / (θ * logb 2 B) + 3 * θ = 6 * θ := by
    field_simp [hθ.ne', hb.ne']
    nlinarith
  rw [heq] at hlong
  have hshort := short_deficit hB ha hell hr hYell
  have hell1 : (1 : ℝ) ≤ S.ell := by exact_mod_cast hell
  have hYp : 0 < Y := by linarith
  have hε0 : 0 ≤ 2 * (S.ell : ℝ) / Y := by positivity
  have hε1 : 2 * (S.ell : ℝ) / Y ≤ 1 := by
    apply (div_le_one hYp).mpr
    linarith
  have hbin0 := binEntropy_nonneg hε0 hε1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < log 2 * logb 2 B := mul_pos (log_pos one_lt_two) hb
  have hbin : 2 * binEntropy (2 * (S.ell : ℝ) / Y) /
      ((r : ℝ) * log 2 * logb 2 B) ≤
      2 * binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B) := by
    apply div_le_div_of_nonneg_left (by positivity) hden
    nlinarith
  change entropyDeficit a B r Y ≤ 12 * θ + 2 * (r : ℝ) / S.ell +
    2 / ((S.ell : ℝ) * logb 2 B) + 4 * (S.ell : ℝ) / Y +
      2 * binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B)
  calc
    _ ≤ 2 * (6 * θ + 1 / ((S.ell : ℝ) * logb 2 B)) +
        2 * (r : ℝ) / S.ell + 4 * (S.ell : ℝ) / Y +
        2 * binEntropy (2 * (S.ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B) := by linarith
    _ ≤ 2 * (6 * θ + 1 / ((S.ell : ℝ) * logb 2 B)) +
        2 * (r : ℝ) / S.ell + 4 * (S.ell : ℝ) / Y +
        2 * binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B) := by linarith
    _ = _ := by ring

#print axioms frame_short_deficit

end LambertDigits.Rates
