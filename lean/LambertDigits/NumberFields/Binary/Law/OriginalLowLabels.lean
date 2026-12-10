import LambertDigits.NumberFields.Binary.Law.OriginalArcPairs
import LambertDigits.NumberFields.Binary.Law.OriginalRealKernel
import LambertDigits.NumberFields.Binary.Law.OriginalLabelWeights
import Mathlib.Data.Int.ModEq

/-!
# The exact original low contribution in joint-label form

The integer arc divisibility condition is precisely equality of the
original recorded phases. Both original support tests are retained.
The real dyadic source and the actual rational defect are unchanged.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual weighted exponent and original marks are retained.
-/
theorem literalPhaseEqIffDefectDvd (r n b : ℕ) :
    (d.literalMarkLabel r n).2 = (d.literalMarkLabel r (n + b)).2 ↔
      (t : ℤ) ∣ originalPairDefect d r n b := by
  change Int.ModEq (t : ℤ) ((d.exponent n : ℤ) - (r : ℤ) * n)
    ((d.exponent (n + b) : ℤ) - (r : ℤ) * (n + b)) ↔ _
  rw [Int.modEq_iff_dvd]
  have he : ((d.exponent (n + b) : ℤ) - (r : ℤ) * (n + b)) -
      ((d.exponent n : ℤ) - (r : ℤ) * n) = originalPairDefect d r n b := by
    unfold originalPairDefect
    push_cast
    ring
  rw [he]

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalLiteralAcceptedIff (r R γ n b : ℕ) :
    acceptedOriginalLabels c t r R γ
      (d.literalMarkLabel r n) (d.literalMarkLabel r (n + b)) ↔
      originalClass d r R γ n ∧ originalClass d r R γ (n + b) ∧
        (t : ℤ) ∣ originalPairDefect d r n b := by
  unfold acceptedOriginalLabels
  rw [literalPhaseEqIffDefectDvd]
  change (d.unitMark n ≠ 0 ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = γ ∧
    d.unitMark (n + b) ≠ 0 ∧ d.unitMark (n + b) % ((c ^ r) ^ R : ℕ) = γ ∧
      (t : ℤ) ∣ originalPairDefect d r n b) ↔ _
  unfold originalClass
  tauto

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalLabelKernelEqArc (r R γ n b : ℕ) (L : ℝ) :
    labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n *
        kernel L ((originalPairDefect d r n b : ℝ) / t) =
      if originalClass d r R γ n ∧ originalClass d r R γ (n + b) then
        LambertDigits.Additive.arcResidueKernel t L (originalPairDefect d r n b) else 0 := by
  rw [labelPairIndicator, originalLiteralAcceptedIff]
  unfold LambertDigits.Additive.arcResidueKernel
  by_cases hn : originalClass d r R γ n <;>
    by_cases hm : originalClass d r R γ (n + b) <;>
    by_cases hd : (t : ℤ) ∣ originalPairDefect d r n b <;>
    simp [hn, hm, hd]

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcLowContributionEqLabelKernel (r R γ : ℕ) (X u : ℝ) :
    originalArcLowContribution d r R γ X u =
      ∑ b ∈ Icc 1 (H X), sourcesMean u (fun n =>
        labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n *
          kernel (L₀ X) ((originalPairDefect d r n b : ℝ) / t)) := by
  unfold originalArcLowContribution
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sourcesMean, originalMarkedSources, sum_filter]
  simp_rw [← originalLabelKernelEqArc d]
  ring

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalRealDefectEqPairDefect (r n b : ℕ) :
    originalRealDefect d b ((r : ℝ) * b / t) n =
      (originalPairDefect d r n b : ℝ) / t := by
  unfold originalRealDefect originalPairDefect
  push_cast
  ring

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcLowContributionEqRealKernelMeans (r R γ : ℕ) (X u : ℝ) :
    originalArcLowContribution d r R γ X u =
      ∑ b ∈ Icc 1 (H X), originalRealKernelMean d X u b ((r : ℝ) * b / t)
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b) := by
  rw [originalArcLowContributionEqLabelKernel]
  simp only [originalRealKernelMean, originalRealDefectEqPairDefect]

end LambertDigits.NumberFields.Binary.Law
#print axioms LambertDigits.NumberFields.Binary.Law.literalPhaseEqIffDefectDvd
#print axioms LambertDigits.NumberFields.Binary.Law.originalLiteralAcceptedIff
#print axioms LambertDigits.NumberFields.Binary.Law.originalLabelKernelEqArc
#print axioms LambertDigits.NumberFields.Binary.Law.originalArcLowContributionEqLabelKernel
#print axioms LambertDigits.NumberFields.Binary.Law.originalRealDefectEqPairDefect
#print axioms LambertDigits.NumberFields.Binary.Law.originalArcLowContributionEqRealKernelMeans
