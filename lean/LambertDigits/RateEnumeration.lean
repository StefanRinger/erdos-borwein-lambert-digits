import LambertDigits.RateEffective
import LambertDigits.Rates.Enumeration

/-!
# Effective integer rates relative to an active-prime enumeration

The enumeration may repeat primes. Its distinct finite prefixes are summed
over the rationals, and `Nat.find` searches for a prescribed natural mass.
Termination follows from the divergence already present in the coefficient
data. The complete existing relative rate theorem then supplies all three
bounds, for the series and its absolute value, with one common threshold.
-/

namespace LambertDigits

/-- `thm:rate`: a computable natural mass cutoff relative to the supplied
enumeration. The coefficient data prove termination; no crossing function
is supplied as an additional input. -/
def rateEnumerationCutoff {a : ℕ} (d : rateCoefficientData a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) (m : ℕ) : ℕ :=
  LambertDigits.Rates.Enumeration.massCutoff e
    (LambertDigits.Rates.Enumeration.massSearchTerminates_of_divergence he d.active_divergence) m

/-- `thm:rate`: the natural cutoff computed from the enumeration reaches
every requested natural active mass. -/
theorem rateEnumerationCutoff_spec {a : ℕ} (d : rateCoefficientData a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) (m : ℕ) :
    (m : ℝ) ≤ rateActiveMass d (rateEnumerationCutoff d e he m : ℝ) :=
  LambertDigits.Rates.Enumeration.massCutoff_spec he d.P₀_prime _ m

/-- `thm:rate`: the real-input interface to the computable rational search.
The target is rounded upward to a natural number before the search. -/
noncomputable def rateEnumerationCrossing {a : ℕ} (d : rateCoefficientData a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) : ℝ → ℝ :=
  LambertDigits.Rates.Enumeration.enumerationCrossing e he d.active_divergence

/-- `thm:rate`: the mass-reaching function required by the existing relative
rate theorem is proved from the supplied enumeration and the original data. -/
theorem rateEnumerationCrossing_spec {a : ℕ} (d : rateCoefficientData a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) :
    rateMassCrossing d.P₀ (rateEnumerationCrossing d e he) :=
  LambertDigits.Rates.Enumeration.enumerationCrossing_spec he d.P₀_prime d.active_divergence

/-- `thm:rate`: all three printed integer-base bounds, simultaneously for
the series and its absolute value, with the common threshold computed
relative to an enumeration of the active primes. Repetitions are permitted;
no injectivity, membership decision or supplied mass crossing is required. -/
theorem effective_multiplicative_series_rate_from_enumeration {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) :
    let C := rateEffectiveConstant a B t.kappa
    let Y0 := rateEffectiveScaleThreshold d B t.kappa t.c0 (rateEnumerationCrossing d e he)
    ∀ x : ℝ, (x = LambertDigits.Resonance.ZeroBlocks.seriesValue B g ∨ x = |LambertDigits.Resonance.ZeroBlocks.seriesValue B g|) →
      (∀ Y : ℝ, Y0 ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |dyadicCanonicalWordFrequency B x r Y w-1/(B:ℝ)^r| ≤
            C*optimizedWordRate (Real.log (rateActiveMass d Y))) ∧
      (∀ Y : ℝ, Y0 ≤ Y → ∀ r : ℕ, 0 < r → r ≤ rateWordLength d Y/2 →
        dyadicCanonicalEntropyDeficit B x r Y ≤
          C*optimizedEntropyRate (Real.log (rateActiveMass d Y))) ∧
      (∀ N : ℕ, Y0^2 ≤ (N:ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |prefixCanonicalWordFrequency B x r N w-1/(B:ℝ)^r| ≤
            C*optimizedWordRate (Real.log (rateActiveMass d N-1))+5/Real.sqrt N) :=
  effective_multiplicative_series_rate_relative hB d hg t hind
    (rateEnumerationCrossing_spec d e he)

end LambertDigits

#print axioms LambertDigits.rateEnumerationCutoff_spec
#print axioms LambertDigits.rateEnumerationCrossing_spec
#print axioms LambertDigits.effective_multiplicative_series_rate_from_enumeration
