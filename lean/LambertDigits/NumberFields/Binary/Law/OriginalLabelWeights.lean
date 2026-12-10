import LambertDigits.NumberFields.Binary.Law.ResonanceMarksApproximation
import LambertDigits.Partial.OriginalLabelWeights

/-! # Exact original two-label weights for the weighted source

both true source labels remain present.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law
export LambertDigits.Partial (labelPairIndicator labelPairIndicatorNormLe
  labelPairIndicatorPeriodic sourceShiftedBadCardLe sourcePairBadCardLe
  sourceLabelPairMismatchLe acceptedOriginalLabels)

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The actual joint
mark/phase test under one periodic record, with its quantified error.
-/
theorem originalLabelPairMismatchLe (r R γ P k b : ℕ) {u M : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u) (hM : 0 ≤ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (K : ℕ → ℂ) (hK : ∀ n, ‖K n‖ ≤ M) :
    ‖sourcesMean u (fun n =>
        labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n * K n) -
      sourcesMean u (fun n =>
        labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b n * K n)‖ ≤
      6 * M * LambertDigits.Binary.badTypeError P k :=
  sourceLabelPairMismatchLe _ _ _ P k b hu hb hM
    (fun n hn hgood => (d.periodicMarkLabel_eq_actual hn hS hgood).symm) K hK

end LambertDigits.NumberFields.Binary.Law
