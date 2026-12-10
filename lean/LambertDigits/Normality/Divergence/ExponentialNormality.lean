import LambertDigits.Normality.Divergence.CommonTail
import LambertDigits.Normality.Divergence.TailEvent
import LambertDigits.Normality.Divergence.Growth
import LambertDigits.Normality.Divergence.ExponentialGeometry
import LambertDigits.Resonance.Natural.BakerFiniteType
import LambertDigits.Normality.Divergence.Exponential.ActualEntropy

/-! Closed exponential normality for the divergence class on every natural scale. -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: thm:I (Theorem 5.1), exact identification of the positive-index
    series with the existing signed entropy frame. -/
theorem seriesValue_eq_integerSeries (B : ℕ) (g : ℕ → ℤ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B g = LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries g B := by
  simpa only [LambertDigits.Resonance.ZeroBlocks.seriesValue, LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n))

/-- Paper: par:orders, both actual geometric frame
    estimates are now closed for the divergence class.
-/
theorem exponentialGeometryInput : ExponentialGeometryInput := by
  intro a d
  exact ⟨d.wordLengthNat_div_scale_tendsto_zero,
    d.modulusNat_div_sampleSize_tendsto_zero⟩

/-- Paper: thm:I (Theorem 5.1), closed finite-type assembly.
    The actual signed entropy, common tail and geometric inputs are all proved. -/
theorem theoremI_of_finiteType
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarDataDiv a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (htype : LambertDigits.Resonance.Geometry.Converse.HasFiniteType
      (LambertDigits.Resonance.Geometry.Converse.logRatio a B)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  rw [seriesValue_eq_integerSeries]
  obtain ⟨hscale, hmodulus⟩ := exponentialGeometryInput d
  apply LambertDigits.Digits.Foundation.EntropyTransfer.isNormal_of_averageAP_signedTruncatedSeries_entropy hB g
    (summableSignedSeries hB ⟨d, hg⟩)
    d.dilationNat d.wordLengthNat (d.truncationLengthNat B) d.modulusNat
    (E := actualCommonTailEvent d B g)
  · exact Filter.Eventually.of_forall (fun Y => d.dilationNat_pos Y)
  · exact Filter.Eventually.of_forall (fun Y => d.modulusNat_pos Y)
  · exact d.wordLengthNat_tendsto
  · exact hscale
  · simpa only [MStarDataDiv.activeSampleSizeNat, MStarDataDiv.dilationNat] using hmodulus
  · filter_upwards [] with Y
    intro r hr n hn hgood e
    exact actualCommonTailEvent_good d B g Y r n hgood e
  · exact activeCommonTailInput d hB g hg
  · exact actualTruncationEntropyInput d hB g hg htype

/-- Paper: thm:I (Theorem 5.1), complete exponential normality. The Baker, signed entropy,
    common-tail and geometry inputs are all discharged for the divergence class. -/
theorem theoremI_complete
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsMStarDiv a g)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  obtain ⟨d, hd⟩ := hg
  exact theoremI_of_finiteType hB d hd
    (LambertDigits.Resonance.Natural.finiteType_of_independent d.two_le_a hB hind)

set_option pp.fullNames true
#check @seriesValue_eq_integerSeries
#print axioms seriesValue_eq_integerSeries
#check @actualCommonTailEvent_good
#print axioms actualCommonTailEvent_good
#check @exponentialGeometryInput
#print axioms exponentialGeometryInput
#check @theoremI_of_finiteType
#print axioms theoremI_of_finiteType
#check @theoremI_complete
#print axioms theoremI_complete
end LambertDigits.Normality.Divergence
