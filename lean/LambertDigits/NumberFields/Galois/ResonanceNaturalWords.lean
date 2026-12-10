import LambertDigits.NumberFields.Galois.ResonanceCircleModel
import LambertDigits.Foundations.Canonical.Binary.NaturalWordSequences

/-! # Natural word frequencies from actual circle limits on all scales

This concluding adapter contains no collision assumption. Its input is
explicitly the phase-conditioned circle limit of the original series
on all scales. Reflection at a negative series value and the finite
average over the original phases are retained. This alone does not assert
a complete original statement of Corollary.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical NNReal

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary LambertDigits.Digits.Laws
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The actual original circle law on every real scale. -/
def allScaleLaw (r : ℕ) : Prop :=
  ∀ ψ : ℕ, ψ < phasePeriod r t →
    Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)) atTop
      (𝓝 (d.circleLaw r ψ))

/-- The cylinder mass of the original law reflected according to the sign. -/
def naturalWordMass (r ψ L v : ℕ) : ℝ :=
  (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)
    (d.circleLaw r ψ))
    (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
      (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)

/-- Natural frequencies with the original normalization q/X. -/
def naturalWordLaw (r : ℕ) : Prop :=
  ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ,
    Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
      (𝓝 (d.naturalWordMass r ψ L v))

/-- Natural frequencies after taking the finite average over phases. -/
def unrestrictedNaturalWordLaw (r : ℕ) : Prop :=
  ∀ L v : ℕ,
    Tendsto (wordNaturalFrequency (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t), d.naturalWordMass r ψ.val L v) /
        (phasePeriod r t : ℝ)))

theorem naturalWordLaw_of_allScaleLaw {r : ℕ} (hr : 1 ≤ r)
    (hall : d.allScaleLaw r) : d.naturalWordLaw r := by
  intro ψ hψ L v
  letI : NullSingletonClass ((d.circleLaw r ψ : FiniteMeasure UnitAddCircle) :
      Measure UnitAddCircle) := (d.circleModelProperties hr ψ hψ).2.1
  exact phase_word_natural_limit_of_weak
    (pow_pos (by have := d.two_le_c; omega : 0 < c) r)
    (phasePeriod r t) ψ (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)
    (hall ψ hψ) L v

/-- Finite identity of the actual counts, before any passage to a limit. -/
theorem natural_word_phase_average (r L v : ℕ) (X : ℝ) :
    (∑ ψ : Fin (phasePeriod r t),
      phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ.val
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v X) /
      (phasePeriod r t : ℝ) =
        wordNaturalFrequency (c ^ r)
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v X :=
  LambertDigits.Binary.natural_word_phase_average (c ^ r) (phasePeriod_pos d.one_le_t)
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v X

theorem unrestrictedNaturalWordLaw_of_naturalWordLaw {r : ℕ}
    (hword : d.naturalWordLaw r) : d.unrestrictedNaturalWordLaw r := by
  intro L v
  exact word_natural_limit_of_phase_limits (phasePeriod_pos d.one_le_t)
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v
    (fun ψ => d.naturalWordMass r ψ.val L v)
    (fun ψ => hword ψ.val ψ.isLt L v)

theorem unrestrictedNaturalWordLaw_of_allScaleLaw {r : ℕ} (hr : 1 ≤ r)
    (hall : d.allScaleLaw r) : d.unrestrictedNaturalWordLaw r :=
  d.unrestrictedNaturalWordLaw_of_naturalWordLaw
    (d.naturalWordLaw_of_allScaleLaw hr hall)

/-- Only the analytic conclusion: the actual input on all scales remains visible. -/
theorem natural_word_laws_from_all_scale_circle_limit {r : ℕ} (hr : 1 ≤ r)
    (hall : d.allScaleLaw r) :
    d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  ⟨d.naturalWordLaw_of_allScaleLaw hr hall,
    d.unrestrictedNaturalWordLaw_of_allScaleLaw hr hall⟩

#print axioms naturalWordLaw_of_allScaleLaw
#print axioms natural_word_phase_average
#print axioms unrestrictedNaturalWordLaw_of_allScaleLaw
#print axioms natural_word_laws_from_all_scale_circle_limit
end LambertDigits.NumberFields.Galois.PartiallyActiveData
