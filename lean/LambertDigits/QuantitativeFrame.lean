import LambertDigits.Rates.FrameConditions
import LambertDigits.Rates.FrameWords
import LambertDigits.Rates.MeanWords
import LambertDigits.Rates.Erdos

/-!
# Quantitative entropy frames and actual word frequencies

Entropies in the frame are in bits. The Erdős bound uses natural
logarithms. These endpoints concern the actual dyadic sample,
including the original word starting positions.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Rates

namespace LambertDigits

/-- The literal coupled entropy budget bounds the
mean letter deficit. The boundary condition is `η_N ≤ 1/2`.
Every entropy and the conditional atom gain in this statement is in bits. -/
theorem quantitative_frame_mean {Θ : Type*} (S : FrameworkScale Θ) (θ : Θ)
    (a : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) {Y : ℝ} (hY : 1 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hη : LambertDigits.Rates.positionsError S Y ≤ 1 / 2)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (hW : ∀ s ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ s w z d, S.modelName θ s w z d ∈ digitsAlphabet B S.ell)
    (hg : ∀ s w e, 0 ≤ S.gain s w e)
    (hatom : ∀ s w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
        S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
        (2 : ℝ) ^ (-S.gain s w e))
    {δ εW εR εG : ℝ}
    (hQ1 : ∀ s, (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤ δ)
    (hQ2 : S.meanRemainderEntropy ≤ εW * S.M * S.ell)
    (hQ3 : conditionalEntropyBit S.mixedMass (S.reconstructedNames θ)
      (S.trueNames (fun _ => a) θ) ≤ εR * S.M * S.ell)
    (hQ5 : (1 - εG) * S.M * S.ell * logb 2 B ≤ S.middleGain) :
    meanLetterDeficit S a B Y ≤ frameError S B Y δ εW εR εG := by
  obtain ⟨hY2, hN⟩ := LambertDigits.Rates.frame_sample_large S hD hY hη
  exact LambertDigits.Rates.frame_mean_deficit S θ a hB ha hD hell hY2 hp hs hN
    hsource hW hA hg hatom hQ1 hQ2 hQ3 hQ5

/-- Every actual reading row has nonnegative
letter entropy deficit. -/
alias quantitative_frame_nonnegative := LambertDigits.Rates.letter_deficit_nonneg

/-- A genuine dilation near the target scale has
the stated normalized entropy deficit. -/
alias quantitative_frame_good_dilation := LambertDigits.Rates.exists_good_dilation

/-- The actual laws at nearby dyadic scales differ
by at most `3θ`, for every finite-alphabet test. -/
alias quantitative_frame_nearby_laws := LambertDigits.Rates.dyadic_law_near_scale

/-- The long-word deficit at the original scale,
including the explicit entropy continuity error. -/
alias quantitative_frame_long_deficit := LambertDigits.Rates.frame_long_deficit

/-- long-to-short entropy transfer with the literal
boundary and binary entropy terms. The estimate also holds for longer words. -/
alias quantitative_frame_short_deficit := LambertDigits.Rates.short_deficit

/-- The optimized square-root entropy deficit,
with all stated finite-scale error terms. -/
alias quantitative_frame_optimized_deficit := LambertDigits.Rates.frame_short_deficit

/-- The original three-term word-frequency estimate.
The square-root terms use natural logarithms, by the sharp Pinsker conversion
from the frame's bit entropy. -/
alias quantitative_word_frequencies := LambertDigits.Rates.frame_words

/-- The bound `15 E^(1/3)` is
uniform in the word length; the original dyadic position error is `2ℓ/Y`.
The hypothesis is the mean of the actual digit-word entropy deficits. -/
alias quantitative_word_frequencies_uniform := LambertDigits.Rates.uniform_words_of_mean

/-- Table-free estimate: the density of integers
having a divisor in `(D/2,D]` is at most `10.2 (log D)^(-δ_F)` for `D ≥ 3`.
The logarithm and the Ford exponent are in natural-logarithm convention. -/
alias effective_divisor_density_bound := LambertDigits.Rates.divisorDensity_le_effective_erdos

end LambertDigits
