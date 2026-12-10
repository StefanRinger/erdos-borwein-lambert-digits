import LambertDigits.Rate
import LambertDigits.Rates.Effective.RealEntropyExact

/-! # The printed short-word entropy rate

The exact final-block charge removes the word-length loss from the
asymptotic entropy part of `thm:rate`, equation `eq:rate-deficit`.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits

/-- `thm:rate`, `eq:rate-deficit`:
the finite frame estimate on the printed short-word range has no
additive `r / ell` loss and retains every displayed scale test.
-/
alias quantitative_frame_short_deficit_exact := LambertDigits.Rates.Effective.frame_short_deficit_exact

/-- `thm:rate`, `eq:rate-deficit`:
the same finite estimate directly from the actual dyadic mean entropy.
-/
alias quantitative_mean_short_deficit_exact := LambertDigits.Rates.Effective.short_deficit_of_mean_exact

/-- `thm:rate`, `eq:rate-deficit`:
for every real scale eventually and every `1 ≤ r ≤ ell / 2`, the
normalized empirical entropy deficit has the printed optimized rate
without an additive word-length ratio. This head is asymptotic.
-/
theorem quantitative_multiplicative_series_entropy_rate_exact {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r →
      r ≤ rateWordLength d Y / 2 →
        dyadicCanonicalEntropyDeficit B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y ≤
          C * optimizedEntropyRate (Real.log (rateActiveMass d Y)) := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  obtain ⟨C, hC, hbound⟩ := LambertDigits.Rates.Effective.Arithmetic.real_digit_entropy_rate_exact d hB hind
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with Y hY
  intro r hr hfit
  have hfit' : 2 * r ≤ LambertDigits.Rates.optimizedWordLength d Y := by
    change r ≤ LambertDigits.Rates.optimizedWordLength d Y / 2 at hfit
    omega
  simpa only [dyadicCanonicalEntropyDeficit, he, optimizedEntropyRate,
    LambertDigits.Rates.activeNu, rateActiveMass] using hY r hr hfit'

/-- `thm:rate`, `eq:rate-deficit`:
the exact asymptotic entropy rate in the coefficient-class notation,
with the actual active prime set and every positive coefficient exposed.
-/
theorem quantitative_extended_multiplicative_series_entropy_rate_exact {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : LambertDigits.Normality.Divergence.IsMStarDiv a g)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ d : rateCoefficientData a, (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r →
        r ≤ rateWordLength d Y / 2 →
          dyadicCanonicalEntropyDeficit B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y ≤
            C * optimizedEntropyRate (Real.log (rateActiveMass d Y)) := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, hd, quantitative_multiplicative_series_entropy_rate_exact hB d hd hind⟩

#print axioms quantitative_frame_short_deficit_exact
#print axioms quantitative_mean_short_deficit_exact
#print axioms quantitative_multiplicative_series_entropy_rate_exact
#print axioms quantitative_extended_multiplicative_series_entropy_rate_exact

end LambertDigits
