import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointPhases
import LambertDigits.Pairs.Arithmetic.UnitCircleConclusion
import LambertDigits.Pairs.Arithmetic.NaturalPairCriteria
import LambertDigits.Pairs.Arithmetic.PureData

/-! # The original natural resonance conclusion from its actual pair excess -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The hypothesis concerns the
original unit residue classes, without an added source congruence. The actual circle limit and both natural word laws hold on every real
scale, for every positive activity coefficient, including one half.
-/
theorem naturalConditionalResonance {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hEx : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r := by
  have hall := d.allScaleLaw_of_unit_window_limits r hr
    (fun ψ hψ h H hH => d.unitFourierWindowMean_tendsto_of_paperExcess
      r hr H hH ψ hψ h H hH (hEx H hH))
  obtain ⟨hword, hfull⟩ :=
    d.natural_word_laws_from_all_scale_circle_limit (by omega) hall
  exact ⟨hall, hword, hfull⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The literal cumulative limsup bound is a sufficient criterion, with no
independent linear majorant and no correlation theorem as a provider.
-/
theorem naturalResonanceFromCumulativeUpper {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hupper : ∀ R : ℕ, 0 < R →
      limsup (fun X : ℝ => ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) :
    d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  naturalConditionalResonance d r hr
    (fun R hR => markedExcessTendstoOfCumulativeUpper d r R hr (hupper R hR))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
All fully active data of Definition are covered. The preceding
coefficient, exponent, unit-mark and circle-measure identities identify
this result with the literal original series and its original model.
-/
theorem fullyActiveNaturalResonance {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (r : ℕ) (hr : 0 < r)
    (hEx : ∀ R : ℕ, 0 < R →
      Tendsto ((fullyActiveData d).paperExcess r R) atTop (𝓝 0)) :
    (fullyActiveData d).allScaleLaw r ∧
      (fullyActiveData d).naturalWordLaw r ∧
      (fullyActiveData d).unrestrictedNaturalWordLaw r :=
  naturalConditionalResonance (fullyActiveData d) r hr hEx

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.naturalConditionalResonance
#print axioms LambertDigits.Pairs.Arithmetic.naturalResonanceFromCumulativeUpper
#print axioms LambertDigits.Pairs.Arithmetic.fullyActiveNaturalResonance
