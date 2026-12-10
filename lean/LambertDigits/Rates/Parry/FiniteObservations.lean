import LambertDigits.Rates.Parry.ReferenceBlocks
import Mathlib.MeasureTheory.Measure.Real

/-! Finite laws of literal measurable observations and their exact projections. -/
noncomputable section
open Finset MeasureTheory LambertDigits.Probability
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {Ω α γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype γ]

/-- The actual finite law of a measurable observation under a probability measure. -/
def finiteObservationLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → α) (hf : ∀ a, MeasurableSet {x | f x = a}) : Law α where
  mass a := μ.real {x | f x = a}
  nonneg _ := measureReal_nonneg
  sum_eq_one := by
    have h := sum_measureReal_preimage_singleton (μ := μ) (univ : Finset α)
      (fun a _ => hf a)
    simpa [Set.preimage] using h

/-- Projection preserves the original measurable observation law exactly. -/
theorem image_finiteObservationLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → α) (hf : ∀ a, MeasurableSet {x | f x = a}) (g : α → γ) (c : γ) :
    (imageLaw (finiteObservationLaw μ f hf) g).mass c = μ.real {x | g (f x) = c} := by
  have h := sum_measureReal_preimage_singleton (μ := μ)
    (univ.filter fun a => g a = c) (fun a _ => hf a)
  change (∑ a, if g a = c then μ.real {x | f x = a} else 0) = _
  rw [← sum_filter]
  have he : f ⁻¹' ↑(univ.filter fun a => g a = c) = {x | g (f x) = c} := by
    ext x
    simp
  rw [he] at h
  simpa [Set.preimage] using h

end LambertDigits.Rates.Parry
