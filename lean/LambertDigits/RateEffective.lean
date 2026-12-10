import LambertDigits.RateAbsolute
import LambertDigits.Rates.Effective.Endpoints

/-! # The effective integer rate

The public statements expose every finite-type input and use one explicit
coefficient and one mass threshold for all later scales. The relative
scale threshold is a literal term in the supplied mass-crossing function.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits

/-- `X:type`: explicitly supplied finite-type constants.
-/
abbrev rateFiniteTypeConstants (a B : ℕ) := LambertDigits.Rates.Effective.FiniteTypeConstants a B

/-- `thm:rate`: original local data with explicit finite-type fields.
-/
abbrev effectiveRateData (a B : ℕ) := LambertDigits.Rates.Effective.CoefficientData a B

/-- `thm:rate`: every original independent-base datum has the explicit
input format, with exactly the same coefficient datum.
-/
alias effective_rate_data_exists := LambertDigits.Rates.Effective.coefficientData_exists

/-- `thm:rate`: the same literal coefficient for all three bounds.
-/
abbrev rateEffectiveConstant (a B : ℕ) (κ : ℝ) : ℝ :=
  LambertDigits.Rates.Effective.effectiveRateConstant a B κ

/-- `thm:rate`: the literal common mass threshold for all later scales.
-/
abbrev rateEffectiveMassThreshold {a : ℕ} (d : rateCoefficientData a)
    (B : ℕ) (κ c0 : ℝ) : ℝ := LambertDigits.Rates.Effective.effectiveRateMassThreshold d B κ c0

/-- `thm:rate`: a supplied location where each requested mass is reached.
-/
abbrev rateMassCrossing (P : Set ℕ) (crossing : ℝ → ℝ) : Prop :=
  LambertDigits.Rates.Effective.IsMassCrossing P crossing

/-- `thm:rate`: the relative explicit scale threshold.
-/
abbrev rateEffectiveScaleThreshold {a : ℕ} (d : rateCoefficientData a)
    (B : ℕ) (κ c0 : ℝ) (crossing : ℝ → ℝ) : ℝ :=
  LambertDigits.Rates.Effective.effectiveRateScaleThreshold d B κ c0 crossing

/-- `thm:rate`: the concrete full-prime crossing
`exp(exp(max(1,t)+94))`, with no selected Mertens constant.
-/
abbrev rateFullPrimeCrossing : ℝ → ℝ := LambertDigits.Rates.Effective.fullPrimeCrossing

/-- `thm:rate`, `eq:rate-dyadic`:
all real scales past one explicit active mass, all positive word lengths.
-/
theorem effective_multiplicative_series_word_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (Y : ℝ) (hmass : rateEffectiveMassThreshold d B t.kappa t.c0 ≤ rateActiveMass d Y)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |dyadicCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y w-1/(B:ℝ)^r| ≤
      rateEffectiveConstant a B t.kappa*optimizedWordRate (Real.log (rateActiveMass d Y)) := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  simpa only [dyadicCanonicalWordFrequency, he, LambertDigits.Rates.activeNu, rateActiveMass]
    using LambertDigits.Rates.Effective.word_rate_of_mass d hB t.two_le_kappa t.c0_pos t.lower_bound Y hmass r hr w hw

/-- `thm:rate`, `eq:rate-deficit`:
the printed entropy bound on the full range `1 ≤ r ≤ ell/2`.
-/
theorem effective_multiplicative_series_entropy_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (Y : ℝ) (hmass : rateEffectiveMassThreshold d B t.kappa t.c0 ≤ rateActiveMass d Y)
    (r : ℕ) (hr : 0 < r) (hfit : r ≤ rateWordLength d Y/2) :
    dyadicCanonicalEntropyDeficit B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r Y ≤
      rateEffectiveConstant a B t.kappa*optimizedEntropyRate (Real.log (rateActiveMass d Y)) := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  have hf : 2*r ≤ LambertDigits.Rates.optimizedWordLength d Y := by change r ≤ LambertDigits.Rates.optimizedWordLength d Y/2 at hfit; omega
  simpa only [dyadicCanonicalEntropyDeficit, he, LambertDigits.Rates.activeNu, rateActiveMass]
    using LambertDigits.Rates.Effective.entropy_rate_of_mass d hB t.two_le_kappa t.c0_pos t.lower_bound Y hmass r hr hf

/-- `thm:rate`, `eq:rate-initial`:
the same explicit coefficient at exactly `v = log(A(N)-1)`.
-/
theorem effective_multiplicative_series_prefix_rate {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (N : ℕ) (hmass : rateEffectiveMassThreshold d B t.kappa t.c0 ≤ rateActiveMass d N)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixCanonicalWordFrequency B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) r N w-1/(B:ℝ)^r| ≤
      rateEffectiveConstant a B t.kappa*optimizedWordRate (Real.log (rateActiveMass d N-1))+5/Real.sqrt N := by
  have he := LambertDigits.Rates.Arithmetic.integerSeries_eq_of_coeff d B hg
  simpa only [prefixCanonicalWordFrequency, he, LambertDigits.Rates.prefixNu, rateActiveMass]
    using LambertDigits.Rates.Effective.prefix_rate_of_mass d hB t.two_le_kappa t.c0_pos t.lower_bound N hmass r hr w hw

/-- `thm:rate`, all three displayed bounds and the absolute-value
sentence. Both `C` and `Y0` are literal terms in the
local data, the finite-type constants and the supplied mass crossing.
The ordinary-prefix condition is exactly `N ≥ Y0²`.
-/
theorem effective_multiplicative_series_rate_relative {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B)
    {crossing : ℝ → ℝ} (hcrossing : rateMassCrossing d.P₀ crossing) :
    let C := rateEffectiveConstant a B t.kappa
    let Y0 := rateEffectiveScaleThreshold d B t.kappa t.c0 crossing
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
            C*optimizedWordRate (Real.log (rateActiveMass d N-1))+5/Real.sqrt N) := by
  dsimp only
  have hmass : ∀ Y : ℝ, rateEffectiveScaleThreshold d B t.kappa t.c0 crossing ≤ Y →
      rateEffectiveMassThreshold d B t.kappa t.c0 ≤ rateActiveMass d Y := by
    intro Y hY
    have hh := LambertDigits.Rates.Effective.mass_ge_of_relativeScaleThreshold hcrossing
      (rateEffectiveMassThreshold d B t.kappa t.c0) Y hY
    linarith
  have hthree : 3 ≤ rateEffectiveScaleThreshold d B t.kappa t.c0 crossing := le_max_left _ _
  have hmassN : ∀ N : ℕ, (rateEffectiveScaleThreshold d B t.kappa t.c0 crossing)^2 ≤ (N:ℝ) →
      rateEffectiveMassThreshold d B t.kappa t.c0 ≤ rateActiveMass d N := by
    intro N hN
    apply hmass
    nlinarith [sq_nonneg (rateEffectiveScaleThreshold d B t.kappa t.c0 crossing-1)]
  have hirr := LambertDigits.Rates.Effective.coefficientSeries_irrational hB d hg hind
  intro x hx
  rcases hx with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro Y hY r hr w hw
      exact effective_multiplicative_series_word_rate hB d hg t Y (hmass Y hY) r hr w hw
    · intro Y hY r hr hfit
      exact effective_multiplicative_series_entropy_rate hB d hg t Y (hmass Y hY) r hr hfit
    · intro N hN r hr w hw
      exact effective_multiplicative_series_prefix_rate hB d hg t N (hmassN N hN) r hr w hw
  · refine ⟨?_, ?_, ?_⟩
    · intro Y hY r hr
      exact LambertDigits.Rates.Effective.wordFrequency_abs_bound (by omega : 0 < B) hirr Y _
        (effective_multiplicative_series_word_rate hB d hg t Y (hmass Y hY) r hr)
    · intro Y hY r hr hfit
      have hy : 1 ≤ Y := by linarith
      simpa only [dyadicCanonicalEntropyDeficit,
        LambertDigits.Rates.Effective.entropyDeficit_abs_of_irrational (by omega : 0 < B) hirr r hy]
        using effective_multiplicative_series_entropy_rate hB d hg t Y (hmass Y hY) r hr hfit
    · intro N hN r hr
      exact LambertDigits.Rates.Effective.prefixWordFrequency_abs_bound (by omega : 0 < B) hirr N _
        (effective_multiplicative_series_prefix_rate hB d hg t N (hmassN N hN) r hr)

/-- `thm:rate`, full-prime relative effectiveness: the concrete
crossing `exp(exp(max(1,t)+94))` removes the external crossing input.
-/
theorem effective_multiplicative_series_rate_full_primes {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : rateFiniteTypeConstants a B)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B)
    (hfull : d.P₀ = {p : ℕ | p.Prime}) :
    let C := rateEffectiveConstant a B t.kappa
    let Y0 := rateEffectiveScaleThreshold d B t.kappa t.c0 rateFullPrimeCrossing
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
            C*optimizedWordRate (Real.log (rateActiveMass d N-1))+5/Real.sqrt N) := by
  apply effective_multiplicative_series_rate_relative hB d hg t hind
  simpa only [hfull] using LambertDigits.Rates.Effective.fullPrimeCrossing_spec

/-- `thm:rate`, literal existential statement: there are common
constants `C,Y0` for all three bounds, simultaneously for the series
and its absolute value. The effective terms are the preceding heads;
this existence corollary may use the divergence witness for a scale.
-/
theorem quantitative_multiplicative_series_rate_complete {a B : ℕ} (hB : 2 ≤ B)
    (d : rateCoefficientData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y0 : ℝ, 3 ≤ Y0 ∧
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
            C*optimizedWordRate (Real.log (rateActiveMass d N-1))+5/Real.sqrt N) := by
  obtain ⟨e, he⟩ := effective_rate_data_exists d hB hind
  have hex : ∀ t : ℝ, ∃ Y : ℝ, t ≤ LambertDigits.Normality.Divergence.activeMass d.P₀ Y := by
    intro t
    exact (d.activeScale_tendsto.eventually_ge_atTop t).exists
  choose crossing hcrossing using hex
  refine ⟨rateEffectiveConstant a B e.finiteType.kappa,
    LambertDigits.Rates.Effective.effectiveRateConstant_pos _ _ _,
    rateEffectiveScaleThreshold d B e.finiteType.kappa e.finiteType.c0 crossing,
    le_max_left _ _, ?_⟩
  exact effective_multiplicative_series_rate_relative hB d hg e.finiteType hind hcrossing

#print axioms effective_rate_data_exists
#print axioms effective_multiplicative_series_word_rate
#print axioms effective_multiplicative_series_entropy_rate
#print axioms effective_multiplicative_series_prefix_rate
#print axioms effective_multiplicative_series_rate_relative
#print axioms effective_multiplicative_series_rate_full_primes
#print axioms quantitative_multiplicative_series_rate_complete
end LambertDigits
