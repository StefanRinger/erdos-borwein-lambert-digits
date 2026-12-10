import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.CorrectionDivisors
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.ZeroEntropy

/-! # The faithful Lambert bridge from `f*` to `f`

Proposition: the actual series difference is the Lambert series with the
prime-power correction coefficients. Absolute convergence justifies the exchange,
and Lemma then gives zero word-entropy rate for this exact difference.
-/

open Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The series difference between the completely additive companion and the
original additive function is exactly the summable Lambert correction.
-/
theorem companionSeries_sub_eq_lambert {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {B : ℕ} (hB : 2 ≤ B) :
    additiveSeries B (additiveCompanion f) - additiveSeries B f =
      lambert B (correctionCoefficients f) := by
  have hs := hf.summable_series hM0 hM hB
  have hsstar := IsArithmeticAdditive.summable_series
    (IsCompletelyAdditive.isArithmeticAdditive (additiveCompanion_isCompletelyAdditive f))
    hM0 (additiveCompanion_primePowerBound hM) hB
  symm
  calc lambert B (correctionCoefficients f) =
      additiveSeries B (lambertDivisorSum (correctionCoefficients f)) :=
        lambert_eq_additiveSeries_divisorSum hB
          (summable_norm_correctionLambertTerm hM0 hM hB)
    _ = ∑' n : ℕ, ((additiveCompanion f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1) -
        (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) := by
          apply tsum_congr
          intro n
          rw [lambertDivisorSum_correctionCoefficients hf (by omega : n + 1 ≠ 0)]
          simp only [Int.cast_sub, sub_div]
    _ = additiveSeries B (additiveCompanion f) - additiveSeries B f :=
      hsstar.tsum_sub hs

/-- The actual additive-companion series difference has zero dyadic word-entropy
rate. This is the zero-entropy input of Proposition, with no additional
Lambert representation hypothesis.
-/
theorem companionDifference_zeroEntropy_dyadic {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R
        (additiveSeries B (additiveCompanion f) - additiveSeries B f) N) ≤ ε * R := by
  rw [companionSeries_sub_eq_lambert hf hM0 hM hB]
  exact lemma_5_2_dyadic hB (summable_correctionCoefficients hM0 hM)

/-- The actual additive-companion series difference also has zero logarithmic
prefix word-entropy rate (Proposition and Lemma).
-/
theorem companionDifference_zeroEntropy_prefix {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      blockEntropy B R (prefFreq B R
        (additiveSeries B (additiveCompanion f) - additiveSeries B f) X) ≤ ε * R := by
  rw [companionSeries_sub_eq_lambert hf hM0 hM hB]
  exact lemma_5_2_prefix hB (summable_correctionCoefficients hM0 hM)

end LambertDigits.Averages
