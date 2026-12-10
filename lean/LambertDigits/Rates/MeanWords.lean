import LambertDigits.Rates.FrameUniformWords
import LambertDigits.Rates.FrameDeficit

/-!
# Quantitative word transfer from the literal mean marginal entropy

Only the two integers `D` and `ell` enter this interface. The arithmetic
source is proved separately, and no abstract source construction is an
input to these deterministic word estimates.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy
open scoped Classical
namespace LambertDigits.Rates

/-- The actual mean entropy deficit per letter over all octave dilations. -/
def meanDyadicLetterDeficit (a : ℕ → ℕ) (B ell D : ℕ) (Y : ℝ) : ℝ :=
  (∑ r : ↥(dilations D),
    (logb 2 B - empiricalNamesEntropy a ell ((D : ℝ) * Y / (r.val : ℝ)) / ell)) /
      (dilations D).card

private def coordinateScale (D ell : ℕ) : FrameworkScale Unit where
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

/-- The corrected constant `15`, directly from the actual mean entropy. -/
theorem uniform_words_of_mean {a : ℕ → ℕ} {B ell D : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hD : 0 < D) (hell : 0 < ell)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ 1 / 216)
    (hlower : 2 / (ell : ℝ) ≤ E) (hYell : 4 * (ell : ℝ) ≤ Y)
    (hYu : 2 * inverseEntropyScale E ≤ Y)
    (hmean : meanDyadicLetterDeficit a B ell D Y ≤ E)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      15 * E ^ ((1 : ℝ) / 3) + 2 * (ell : ℝ) / Y :=
  frame_uniform_words (coordinateScale D ell) hB ha hD hell hE hsmall hlower hYell hYu hmean r hr w hw

/-- Entropy deficit obtained directly from the actual mean entropy. -/
theorem short_deficit_of_mean {a : ℕ → ℕ} {B ell D r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hD : 0 < D) (hell : 0 < ell) (hr : 0 < r)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E ≤ logb 2 B / 36)
    (hYell : 4 * (ell : ℝ) ≤ Y) (hYsqrt : 2 * sqrt (logb 2 B / E) ≤ Y)
    (hmean : meanDyadicLetterDeficit a B ell D Y ≤ E) :
    entropyDeficit a B r Y ≤ 12 * sqrt (E / logb 2 B) + 2 * (r : ℝ) / ell +
      2 / ((ell : ℝ) * logb 2 B) + 4 * (ell : ℝ) / Y +
        2 * binEntropy (2 * (ell : ℝ) / Y) / (log 2 * logb 2 B) :=
  frame_short_deficit (coordinateScale D ell) hB ha hD hell hr hE hsmall hYell hYsqrt hmean

end LambertDigits.Rates

#print axioms LambertDigits.Rates.uniform_words_of_mean
#print axioms LambertDigits.Rates.short_deficit_of_mean
