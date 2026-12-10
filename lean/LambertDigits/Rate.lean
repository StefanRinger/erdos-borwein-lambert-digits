import LambertDigits.Rates.Endpoints
import LambertDigits.Rates.RealEntropyRate

/-! # Optimized word discrepancy for multiplicative coefficient series

The statements give the optimized asymptotic rate in `thm:rate`.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits

/-- The actual coefficient datum, including its active
prime set and finite exceptional factors. -/
abbrev rateCoefficientData (a : ℕ) := LambertDigits.Normality.Divergence.MStarDataDiv a

/-- The active reciprocal mass, including the initial two. -/
abbrev rateActiveMass {a : ℕ} (d : rateCoefficientData a) (Y : ℝ) : ℝ :=
  LambertDigits.Normality.Divergence.activeMass d.P₀ Y

/-- Optimized form: the discrepancy exponent. -/
abbrev optimizedWordExponent : ℝ := LambertDigits.Rates.wordExponent

/-- Optimized form: ν to the negative optimized
exponent, multiplied by the cube root of log ν. -/
abbrev optimizedWordRate (ν : ℝ) : ℝ := LambertDigits.Rates.wordRate ν

/-- Literal word frequency on the real dyadic position set. -/
abbrev dyadicCanonicalWordFrequency (B : ℕ) (x : ℝ) (r : ℕ) (Y : ℝ)
    (w : Fin r → ℕ) : ℝ :=
  LambertDigits.Rates.wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y w

/-- The literal number of occurrences at starts 0,...,N−1,
divided by N; words may extend beyond the end of the prefix. -/
abbrev prefixCanonicalWordFrequency (B : ℕ) (x : ℝ) (r N : ℕ)
    (w : Fin r → ℕ) : ℝ :=
  LambertDigits.Rates.prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r N w

/-- Optimized form: the exponent is
δ_F/(3(1+δ_F)). -/
theorem quantitative_word_rate_exponent :
    optimizedWordExponent = LambertDigits.Rates.fordExponent / (3 * (1 + LambertDigits.Rates.fordExponent)) :=
  LambertDigits.Rates.wordExponent_eq_probe

/-- Optimized form. Every multiplicative
coefficient datum has uniform absolute word discrepancy at all real dyadic
scales and all natural prefixes, for every positive word length.
Asymptotic portion; the algorithmic threshold assertion is not included. -/
theorem quantitative_multiplicative_series_word_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |dyadicCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y w - 1 / (B : ℝ)^r| ≤
            C * optimizedWordRate (Real.log (rateActiveMass d Y))) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w - 1 / (B : ℝ)^r| ≤
            C * optimizedWordRate (Real.log (rateActiveMass d N - 1)) + 5 / Real.sqrt N) := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  obtain ⟨C,hC,hreal,hprefix⟩ := LambertDigits.Rates.Arithmetic.uniform_digit_word_rate d hB hind
  refine ⟨C,hC,?_,?_⟩
  · simpa only [dyadicCanonicalWordFrequency, he,
      LambertDigits.Rates.activeNu, rateActiveMass] using hreal
  · simpa only [prefixCanonicalWordFrequency, he,
      LambertDigits.Rates.prefixNu, rateActiveMass] using hprefix

/-- Optimized form, in the original
coefficient-class notation. The witness exposes the active prime set used
by the rate and exactly reproduces every positive coefficient.
Asymptotic portion; the algorithmic threshold assertion is not included. -/
theorem quantitative_extended_multiplicative_series_word_rate {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : LambertDigits.Normality.Divergence.IsMStarDiv a g)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ d : rateCoefficientData a, (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          (∀ j, w j < B) →
            |dyadicCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y w - 1 / (B : ℝ)^r| ≤
              C * optimizedWordRate (Real.log (rateActiveMass d Y))) ∧
        (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          (∀ j, w j < B) →
            |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w - 1 / (B : ℝ)^r| ≤
              C * optimizedWordRate (Real.log (rateActiveMass d N - 1)) + 5 / Real.sqrt N) := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,hd,quantitative_multiplicative_series_word_rate hB d hd hind⟩

/-- Optimized form: the entropy rate. -/
abbrev optimizedEntropyRate (ν : ℝ) : ℝ := LambertDigits.Rates.entropyRate ν

/-- The actual optimized word length at the given scale. -/
abbrev rateWordLength {a : ℕ} (d : rateCoefficientData a) (Y : ℝ) : ℕ :=
  LambertDigits.Rates.optimizedWordLength d Y

/-- The normalized empirical word entropy deficit in bits. -/
abbrev dyadicCanonicalEntropyDeficit (B : ℕ) (x : ℝ) (r : ℕ) (Y : ℝ) : ℝ :=
  LambertDigits.Rates.entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B r Y

/-- Optimized form. The normalized
entropy deficit obeys the optimized rate at every real scale and positive
word length. Asymptotic portion; the algorithmic threshold assertion is not included. -/
theorem quantitative_multiplicative_series_entropy_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r →
      dyadicCanonicalEntropyDeficit B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y ≤
        C * optimizedEntropyRate (Real.log (rateActiveMass d Y)) +
          2 * (r : ℝ) / (rateWordLength d Y : ℝ) := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  obtain ⟨C,hC,hbound⟩ := LambertDigits.Rates.Arithmetic.real_digit_entropy_rate d hB hind
  refine ⟨C,hC,?_⟩
  simpa only [dyadicCanonicalEntropyDeficit, he, optimizedEntropyRate,
    LambertDigits.Rates.activeNu, rateActiveMass, rateWordLength] using hbound

#print axioms quantitative_multiplicative_series_entropy_rate

#print axioms quantitative_multiplicative_series_word_rate
#print axioms quantitative_extended_multiplicative_series_word_rate
end LambertDigits
