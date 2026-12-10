import LambertDigits.PisotWordRate
import LambertDigits.Pisot.Rates.TraceEntropyAtMass
import LambertDigits.Pisot.Rates.RelativeWordRate
import LambertDigits.Rates.Enumeration.Crossing

/-! # The effective relative Pisot rate

The printed local coefficient data and finite-type constants are
augmented by a finite spectral certificate for the minimal polynomial.
Every subsequent grid, geometric constant, entropy budget, mass test
and reading threshold is a displayed term. The supplied active-prime
enumeration is searched through exact distinct rational prefixes.
-/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Pisot.Rates LambertDigits.Rates.Effective
open scoped Classical
namespace LambertDigits
set_option backward.isDefEq.respectTransparency false

/-- `thm:rate-pisot`: the finite spectral certificate and the
same supplied finite-type constants as in `thm:rate`.
-/
abbrev pisotRateFiniteData (a : ℕ) {β : ℝ} (hβ : IsPisot β) := PisotRateData a hβ

/-- `thm:rate-pisot`: the auxiliary certificates always exist;
this existence theorem does not select any rate or reading threshold.
-/
theorem pisot_rate_finite_data_exists {a : ℕ} {β : ℝ} (hβ : IsPisot β)
    (hq : 2 ≤ pisotDegree β) (d : MStarDataDiv a) :
    Nonempty (pisotRateFiniteData a hβ) := pisotRateData_nonempty hβ hq d.two_le_a

/-- `thm:rate-pisot`: the literal common word-rate coefficient.
-/
def pisotEffectiveWordConstant {a : ℕ} {β : ℝ} (hβ : IsPisot β)
    (t : pisotRateFiniteData a hβ) : ℝ :=
  effectiveRadixCoefficient hβ (traceEntropyCoefficient hβ t) + 2

/-- `thm:rate-pisot`: the literal common reading threshold,
relative to the supplied active-mass crossing.
-/
def pisotEffectiveScaleThreshold {a : ℕ} {β : ℝ} (d : MStarDataDiv a)
    (hβ : IsPisot β) (t : pisotRateFiniteData a hβ) (crossing : ℝ → ℝ) : ℝ :=
  effectiveRadixScale d hβ (traceRateGrid β) (traceEntropyCoefficient hβ t)
    (traceEntropyMass d hβ t) crossing

/-- `thm:rate-pisot`: both printed word estimates at every
larger scale, with an explicit coefficient and a single explicit
threshold, simultaneously for every permitted normalizing exponent.
No asymptotic entropy or scale condition is supplied as a premise.
-/
theorem effective_pisot_word_rate_relative {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (d : MStarDataDiv a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : pisotRateFiniteData a hβ)
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing d.P₀ crossing) :
    let C := pisotEffectiveWordConstant hβ t
    let Y₀ := pisotEffectiveScaleThreshold d hβ t crossing
    0 < C ∧ 3 ≤ Y₀ ∧ ∀ M : ℕ, |betaSeries β g| < β^M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5/sqrt N) := by
  have he : betaSeries β g = betaSeries β d.coeff := by
    unfold betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  have hh := relative_normalized_word_rate_of_entropy d hβ (betaSeries β d.coeff)
    (traceRateGrid β) (traceRateGrid_pos β) (traceEntropyCoefficient_pos d hβ t)
    (trace_series_near_entropy_of_mass d hβ t) hcrossing
  simpa only [he, pisotEffectiveWordConstant, pisotEffectiveScaleThreshold, prefixNu] using hh

/-- `thm:rate-pisot`: exact rational prefix search, with
termination proved from the original active-prime divergence.
-/
def pisotRateEnumerationCrossing {a : ℕ} (d : MStarDataDiv a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) : ℝ → ℝ :=
  LambertDigits.Rates.Enumeration.enumerationCrossing e he d.active_divergence

theorem pisotRateEnumerationCrossing_spec {a : ℕ} (d : MStarDataDiv a)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) :
    IsMassCrossing d.P₀ (pisotRateEnumerationCrossing d e he) :=
  LambertDigits.Rates.Enumeration.enumerationCrossing_spec he d.P₀_prime d.active_divergence

/-- `thm:rate-pisot`: the complete effective word rate relative
to an enumeration of the active primes. Repetitions are permitted;
neither an injectivity proof nor a separate mass crossing is required.
-/
theorem effective_pisot_word_rate_from_enumeration {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (d : MStarDataDiv a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : pisotRateFiniteData a hβ)
    (e : ℕ → ℕ) (he : Set.range e = d.P₀) :
    let C := pisotEffectiveWordConstant hβ t
    let Y₀ := pisotEffectiveScaleThreshold d hβ t (pisotRateEnumerationCrossing d e he)
    0 < C ∧ 3 ≤ Y₀ ∧ ∀ M : ℕ, |betaSeries β g| < β^M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5/sqrt N) :=
  effective_pisot_word_rate_relative hβ d hg t (pisotRateEnumerationCrossing_spec d e he)

end LambertDigits
#print axioms LambertDigits.pisot_rate_finite_data_exists
#print axioms LambertDigits.effective_pisot_word_rate_relative
#print axioms LambertDigits.pisotRateEnumerationCrossing_spec
#print axioms LambertDigits.effective_pisot_word_rate_from_enumeration
