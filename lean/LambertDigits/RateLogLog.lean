import LambertDigits.Rate
import LambertDigits.Rates.Effective.LogLogActual
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! # Triple-logarithmic discrepancy for integer Lambert series

`cor:rate-loglog`. These heads
cover both printed coefficient classes and the relative effective
version with an explicitly supplied lower bound for the active mass.
-/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits

/-- `cor:rate-loglog`: the literal triple- and fourth-logarithm rate.
-/
abbrev iteratedLogWordRate (N : ℝ) : ℝ := LambertDigits.Rates.Effective.tripleLogRate N

/-- `cor:rate-loglog`, active-Mertens case: the actual prefix
discrepancy has the printed triple-logarithmic rate, uniformly in all
positive word lengths.
-/
theorem quantitative_active_mertens_series_loglog_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B)
    {density : ℝ} (hdensity : 0 < density)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens d.P₀ density) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w -
          1 / (B : ℝ)^r| ≤ C * iteratedLogWordRate N := by
  obtain ⟨C, hC, _hdyadic, hprefix⟩ :=
    quantitative_multiplicative_series_word_rate hB d hg hind
  refine ⟨LambertDigits.Rates.Effective.logLogConstant C,
    LambertDigits.Rates.Effective.logLogConstant_pos hC.le, ?_⟩
  exact LambertDigits.Rates.Effective.prefix_loglog_rate_of_active_mertens
    (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g)) d.P₀ hdensity hC.le hM hprefix

/-- `cor:rate-loglog`, original active-Mertens coefficient class:
the existing data-class adapter retains every positive coefficient.
-/
theorem quantitative_mertens_class_series_loglog_rate {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w -
          1 / (B : ℝ)^r| ≤ C * iteratedLogWordRate N := by
  obtain ⟨d, hd⟩ := hg
  exact quantitative_active_mertens_series_loglog_rate hB
    (LambertDigits.Normality.Divergence.MStarDataDiv.ofMertens d) hd hind d.κ₀_pos d.active_mertens

/-- `cor:rate-loglog`, full-prime case `g ∈ M_a`: the existing
Mertens theorem and coefficient-class inclusion discharge its prime
mass hypothesis.
-/
theorem quantitative_multiplicative_series_loglog_rate {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : LambertDigits.Resonance.ZeroBlocks.IsM a g)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w -
          1 / (B : ℝ)^r| ≤ C * iteratedLogWordRate N :=
  quantitative_mertens_class_series_loglog_rate hB hg.isMStar hind

/-- `cor:rate-loglog`, effective form: all local growth and
finite-type constants are fields, and the lower active-mass estimate
includes its coefficient, additive error and starting point. Both the
displayed rate coefficient and the sufficient scale threshold are
explicit terms in those inputs.
-/
theorem effective_active_mertens_series_loglog_rate {a B : ℕ} (hB : 2 ≤ B)
    (e : LambertDigits.Rates.Effective.CoefficientData a B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = e.coefficients.coeff n)
    (lower : LambertDigits.Rates.Effective.ActiveMassLowerBound e.coefficients.P₀)
    (N : ℕ) (hN : LambertDigits.Rates.Effective.logLogDataThreshold e lower ≤ (N : ℝ))
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w -
      1 / (B : ℝ)^r| ≤ LambertDigits.Rates.Effective.logLogDataConstant e * iteratedLogWordRate N := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff e.coefficients B hg
  simpa only [prefixCanonicalWordFrequency, he, iteratedLogWordRate] using
    LambertDigits.Rates.Effective.actual_series_loglog_rate_of_lower_bound hB e lower N hN r hr w hw

end LambertDigits
