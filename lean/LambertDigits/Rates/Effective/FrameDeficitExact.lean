import LambertDigits.Rates.Effective.ShortEntropyExact
import LambertDigits.Rates.MeanWords

/-! # Exact short-word entropy from the finite frame

`thm:rate`, equation `eq:rate-deficit`.
All hypotheses are finite scale tests, and the word-length range is
retained explicitly. No asymptotic witness enters these statements.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Rates
open scoped Classical

namespace LambertDigits.Rates.Effective

/-- `thm:rate`, `eq:rate-deficit`:
the finite frame estimate charges exactly the last incomplete block.
-/
theorem frame_short_deficit_exact {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B r : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) (hr : 0 < r) (hfit : 2 * r ≤ S.ell)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ logb 2 B / 36)
    (hYell : 4 * (S.ell : ℝ) ≤ Y)
    (hYsqrt : 2 * sqrt (logb 2 B / E) ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E) :
    entropyDeficit a B r Y ≤ 12 * sqrt (E / logb 2 B) +
      2 / ((S.ell : ℝ) * logb 2 B) + 2 * (S.ell : ℝ) / Y +
      binEntropy (2 * (S.ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B) := by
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
  have hshort := short_deficit_exact hB ha hell hr hfit hYell
  change entropyDeficit a B r Y ≤ 12 * θ +
    2 / ((S.ell : ℝ) * logb 2 B) + 2 * (S.ell : ℝ) / Y +
      binEntropy (2 * (S.ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B)
  calc
    _ ≤ 2 * (6 * θ + 1 / ((S.ell : ℝ) * logb 2 B)) +
        2 * (S.ell : ℝ) / Y +
        binEntropy (2 * (S.ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B) := by linarith
    _ = _ := by ring

private def exactCoordinateScale (D ell : ℕ) : FrameworkScale Unit where
  D := D
  ell := ell
  p := fun _ _ => 0
  source := fun _ n => n
  Z := fun _ n => n
  zStar := fun _ n => n
  W := fun _ _ => 0
  restAlphabet := {0}
  modelName := fun _ _ _ _ _ _ => 0
  eta := fun _ _ _ => 0
  gain := fun _ _ _ => 0

/-- `thm:rate`, `eq:rate-deficit`:
the exact finite conclusion depends only on the actual mean entropy,
the two integer scale parameters, and the displayed scalar tests.
-/
theorem short_deficit_of_mean_exact {a : ℕ → ℕ} {B ell D r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hD : 0 < D) (hell : 0 < ell)
    (hr : 0 < r) (hfit : 2 * r ≤ ell)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ logb 2 B / 36)
    (hYell : 4 * (ell : ℝ) ≤ Y) (hYsqrt : 2 * sqrt (logb 2 B / E) ≤ Y)
    (hmean : meanDyadicLetterDeficit a B ell D Y ≤ E) :
    entropyDeficit a B r Y ≤ 12 * sqrt (E / logb 2 B) +
      2 / ((ell : ℝ) * logb 2 B) + 2 * (ell : ℝ) / Y +
        binEntropy (2 * (ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B) :=
  frame_short_deficit_exact (exactCoordinateScale D ell) hB ha hD hell hr hfit
    hE hsmall hYell hYsqrt hmean

/-- `thm:rate`, `eq:rate-deficit`:
a word-length-uniform upper bound for the exact finite estimate.
The harmless scalar coefficients match the existing budget bookkeeping.
-/
theorem short_deficit_of_mean_exact_uniform {a : ℕ → ℕ} {B ell D r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hD : 0 < D) (hell : 0 < ell)
    (hr : 0 < r) (hfit : 2 * r ≤ ell)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ logb 2 B / 36)
    (hYell : 4 * (ell : ℝ) ≤ Y) (hYsqrt : 2 * sqrt (logb 2 B / E) ≤ Y)
    (hmean : meanDyadicLetterDeficit a B ell D Y ≤ E) :
    entropyDeficit a B r Y ≤ 12 * sqrt (E / logb 2 B) +
      2 / ((ell : ℝ) * logb 2 B) + 4 * (ell : ℝ) / Y +
        2 * binEntropy (2 * (ell : ℝ) / Y) / (log 2 * logb 2 B) := by
  have hmain := short_deficit_of_mean_exact hB ha hD hell hr hfit hE hsmall hYell hYsqrt hmean
  have hell1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hYp : 0 < Y := by linarith
  have hε0 : 0 ≤ 2 * (ell : ℝ) / Y := by positivity
  have hε1 : 2 * (ell : ℝ) / Y ≤ 1 := (div_le_one hYp).mpr (by linarith)
  have hb0 := binEntropy_nonneg hε0 hε1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < log 2 * logb 2 B := mul_pos (log_pos one_lt_two) (digit_entropy_pos hB)
  have hbin : binEntropy (2 * (ell : ℝ) / Y) / ((r : ℝ) * log 2 * logb 2 B) ≤
      binEntropy (2 * (ell : ℝ) / Y) / (log 2 * logb 2 B) := by
    apply div_le_div_of_nonneg_left hb0 hden
    nlinarith
  have hbin0 := div_nonneg hb0 hden.le
  have hboundary : 0 ≤ (ell : ℝ) / Y := by positivity
  simp only [mul_div_assoc] at hmain hbin hbin0 hboundary ⊢
  linarith

#print axioms frame_short_deficit_exact
#print axioms short_deficit_of_mean_exact
#print axioms short_deficit_of_mean_exact_uniform

end LambertDigits.Rates.Effective
