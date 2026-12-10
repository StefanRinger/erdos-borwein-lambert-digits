import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointPhases
import LambertDigits.NumberFields.Binary.Law.UnitCircleConclusion
import LambertDigits.NumberFields.Binary.Law.ModelConsequences

/-! # The genuine circle and word laws from the weighted pair excess

every limit retains the actual coefficient series,
ordinary real-scale averaging, original unit mark and original phase.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Law

/-- The actual weighted pair excess gives the original circle and both word laws. -/
theorem naturalConditionalResonance {c t : ℕ}
    (d : PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hEx : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r := by
  have hall := d.allScaleLaw_of_unit_window_limits r hr
    (fun ψ hψ h H hH => d.unitFourierWindowMean_tendsto_of_paperExcess
      r hr H hH ψ hψ h H hH (hEx H hH))
  obtain ⟨hword, hfull⟩ :=
    d.natural_word_laws_from_all_scale_circle_limit (by omega) hall
  exact ⟨hall, hword, hfull⟩

/-- the literal weighted arithmetic series is not normal.
-/
theorem notNormal_of_paperExcess {c t : ℕ} (d : PartiallyActiveData c t)
    (r : ℕ) (hr : 0 < r)
    (hEx : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) :=
  notNormalOfAllScaleLaw d (by omega) (naturalConditionalResonance d r hr hEx).1

#print axioms naturalConditionalResonance
#print axioms notNormal_of_paperExcess
end LambertDigits.NumberFields.Binary.Law
