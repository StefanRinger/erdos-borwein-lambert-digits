import LambertDigits.RateEntropy
import LambertDigits.Rates.Effective.SeriesReflection

/-! # The same quantitative bounds for the absolute value

`thm:rate`, its final sentence. The finite reflection preserves
all positions, word lengths, and bounds exactly. Irrationality is
discharged from the already proved independent-base normality theorem.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits

/-- `thm:rate`, final sentence: a uniform dyadic discrepancy
bound for an irrational number also holds for its absolute value,
with exactly the same numerical bound at the same real scale.
-/
alias quantitative_absolute_word_bound := LambertDigits.Rates.Effective.wordFrequency_abs_bound

/-- `thm:rate`, final sentence: every ordinary-prefix word
bound is preserved exactly by passing to the absolute value.
-/
alias quantitative_absolute_prefix_word_bound := LambertDigits.Rates.Effective.prefixWordFrequency_abs_bound

/-- `thm:rate`, final sentence: the empirical entropy deficit
is exactly unchanged under absolute value for an irrational source.
-/
alias canonical_entropy_deficit_abs_eq := LambertDigits.Rates.Effective.entropyDeficit_abs_of_irrational

/-- `thm:rate`, `eq:rate-dyadic`, `eq:rate-initial`, final
absolute-value sentence. The actual absolute value
has both asymptotic word bounds with the original constant and mass
conventions. No extra irrationality assumption is present.
-/
theorem quantitative_multiplicative_absolute_series_word_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |dyadicCanonicalWordFrequency B |LambertDigits.Resonance.ZeroBlocks.seriesValue B g| r Y w - 1 / (B : ℝ)^r| ≤
            C * optimizedWordRate (Real.log (rateActiveMass d Y))) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |prefixCanonicalWordFrequency B |LambertDigits.Resonance.ZeroBlocks.seriesValue B g| r N w - 1 / (B : ℝ)^r| ≤
            C * optimizedWordRate (Real.log (rateActiveMass d N - 1)) + 5 / Real.sqrt N) := by
  have hirr := LambertDigits.Rates.Effective.coefficientSeries_irrational hB d hg hind
  obtain ⟨C, hC, hreal, hprefix⟩ := quantitative_multiplicative_series_word_rate hB d hg hind
  refine ⟨C, hC, ?_, ?_⟩
  · filter_upwards [hreal] with Y hY
    intro r hr
    exact LambertDigits.Rates.Effective.wordFrequency_abs_bound (by omega : 0 < B) hirr Y _ (hY r hr)
  · filter_upwards [hprefix] with N hN
    intro r hr
    exact LambertDigits.Rates.Effective.prefixWordFrequency_abs_bound (by omega : 0 < B) hirr N _ (hN r hr)

/-- `thm:rate`, `eq:rate-deficit`, final absolute-value
sentence. The absolute-value series satisfies the
exact asymptotic entropy rate on `1 ≤ r ≤ ell / 2`, with no extra
irrationality assumption and no additive word-length loss.
-/
theorem quantitative_multiplicative_absolute_series_entropy_rate_exact {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r →
      r ≤ rateWordLength d Y / 2 →
        dyadicCanonicalEntropyDeficit B |LambertDigits.Resonance.ZeroBlocks.seriesValue B g| r Y ≤
          C * optimizedEntropyRate (Real.log (rateActiveMass d Y)) := by
  have hirr := LambertDigits.Rates.Effective.coefficientSeries_irrational hB d hg hind
  obtain ⟨C, hC, hbound⟩ := quantitative_multiplicative_series_entropy_rate_exact hB d hg hind
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with Y hY hY1
  intro r hr hfit
  simpa only [dyadicCanonicalEntropyDeficit,
    LambertDigits.Rates.Effective.entropyDeficit_abs_of_irrational (by omega : 0 < B) hirr r hY1]
      using hY r hr hfit

#print axioms quantitative_absolute_word_bound
#print axioms quantitative_absolute_prefix_word_bound
#print axioms canonical_entropy_deficit_abs_eq
#print axioms quantitative_multiplicative_absolute_series_word_rate
#print axioms quantitative_multiplicative_absolute_series_entropy_rate_exact

end LambertDigits
