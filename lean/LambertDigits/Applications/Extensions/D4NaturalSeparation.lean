import LambertDigits.Applications.Extensions.D4Circle
import LambertDigits.Applications.Extensions.BinaryCylinderFourier
import LambertDigits.Applications.Extensions.BinaryStartingParity
import LambertDigits.Resonance.Natural.GeneralNatural

/-! # A genuine finite word distinguishes the two d4 starting parities

. The single differing Fourier coefficient is to
be supplied by the preceding positive finite alternating logarithmic
average. It is not a new paper assumption. The AS input is discharged
by LambertDigits.Distribution.theoremAS_fullyActive in the later assembly.

The final statement uses one-based first-digit positions h and real
prefix scales X. Even h corresponds to prefix phase one, and odd h
to prefix phase zero; the finite shift is proved separately.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal ENNReal

namespace LambertDigits.Applications.Extensions
open LambertDigits.Digits.Laws LambertDigits.Binary

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the probability
of the genuine finite binary word under the complete original law. -/
def d4WordMass (ψ L v : ℕ) : ℝ :=
  (d4Circle ψ).real
    (circleCylinder ((v : ℝ) / (2 : ℝ)^L) (((v : ℝ) + 1) / (2 : ℝ)^L))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
phase-word frequency of the original d4 series has its natural limit
through all real prefix scales. -/
theorem d4PhaseWordNatural (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ψ : ℕ) (hψ : ψ < 2) (L v : ℕ) :
    Tendsto (phaseWordNaturalFrequency 2 2 ψ d4Value L v)
      atTop (𝓝 (d4WordMass ψ L v)) := by
  have h := (LambertDigits.Resonance.Natural.generalNaturalConclusion_of_theoremAS hAS
    (c := 2) (r := 1) (t := 2) d4Data
    (by norm_num) (by norm_num) (by norm_num)).2.1 ψ
      (by simpa only [phasePeriod_one] using hψ) L v
  simp only [pow_one, phasePeriod_one, d4SeriesValue,
    signedCircleLaw, if_pos d4ValueNonnegative] at h
  change Tendsto (phaseWordNaturalFrequency 2 2 ψ d4Value L v)
    atTop (𝓝 (d4WordMass ψ L v)) at h
  exact h

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the one-based
starting parity is kept literal; its source model phase is reversed. -/
theorem d4StartingParityWordNatural (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (a : ℕ) (ha : a < 2) (L v : ℕ) :
    Tendsto (binaryStartingParityFrequency a d4Value L v)
      atTop (𝓝 (d4WordMass ((a + 1) % 2) L v)) :=
  binaryStartingParityTendsto a ha d4Value L v
    (d4PhaseWordNatural hAS ((a + 1) % 2) (Nat.mod_lt _ (by decide)) L v)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the completed
Fourier separation supplies a nonempty actual word with different
probabilities. No cylinder-separation contract is assumed. -/
theorem d4DistinctWordProbabilities (k : ℤ)
    (hk : d4Fourier 0 k ≠ d4Fourier 1 k) :
    ∃ L v : ℕ, 0 < L ∧ v < 2^L ∧ d4WordMass 0 L v ≠ d4WordMass 1 L v := by
  obtain ⟨L, v, hL, hv, hmass⟩ :=
    existsBinaryCylinderNeOfFourierNe (d4Circle 0) (d4Circle 1) k hk
  refine ⟨L, v, hL, hv, ?_⟩
  intro he
  apply hmass
  exact (measureReal_eq_measureReal_iff
    (measure_ne_top (d4Circle 0) _) (measure_ne_top (d4Circle 1) _)).mp he

/-- Paper: prop:carry-phase-d4 (Proposition D.2), a nonempty finite
binary word has two different genuine natural frequencies on even
and odd first-digit positions of the original d4 value. -/
theorem d4DifferentNaturalWordOfFourierNe (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (k : ℤ) (hk : d4Fourier 0 k ≠ d4Fourier 1 k) :
    ∃ L v : ℕ, 0 < L ∧ v < 2^L ∧
      d4WordMass 0 L v ≠ d4WordMass 1 L v ∧
      Tendsto (binaryStartingParityFrequency 0 d4Value L v)
        atTop (𝓝 (d4WordMass 1 L v)) ∧
      Tendsto (binaryStartingParityFrequency 1 d4Value L v)
        atTop (𝓝 (d4WordMass 0 L v)) := by
  obtain ⟨L, v, hL, hv, hmass⟩ := d4DistinctWordProbabilities k hk
  refine ⟨L, v, hL, hv, hmass, ?_, ?_⟩
  · simpa using
      d4StartingParityWordNatural hAS 0 (by decide) L v
  · simpa using
      d4StartingParityWordNatural hAS 1 (by decide) L v

end LambertDigits.Applications.Extensions
