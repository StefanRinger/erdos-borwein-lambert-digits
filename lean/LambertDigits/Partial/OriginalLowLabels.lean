import LambertDigits.Partial.OriginalArcPairs
import LambertDigits.Partial.OriginalRealKernel
import LambertDigits.Partial.OriginalLabelWeights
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
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-kernel (Equation C.7; Theorem), original
phase equality is exactly divisibility of the true pair defect by t.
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

/-- Paper: eq:res-kernel (Equation C.7; Theorem), the
accepted literal pair keeps both original marks and the full arc residue test.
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

/-- Paper: eq:res-kernel (Equation C.7; Theorem), the
literal joint-label kernel is exactly the original marked arc kernel.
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

/-- Paper: eq:res-kernel (Equation C.7; Theorem), exact
low-frequency contribution on the unchanged real dyadic source, with
all positive source gaps and the original joint-label acceptance test.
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

/-- Paper: eq:res-kernel (Equation C.7; Theorem), the
free real target r*b/t retains the original signed integer defect.
-/
theorem originalRealDefectEqPairDefect (r n b : ℕ) :
    originalRealDefect d b ((r : ℝ) * b / t) n =
      (originalPairDefect d r n b : ℝ) / t := by
  unfold originalRealDefect originalPairDefect
  push_cast
  ring

/-- Paper: eq:res-kernel (Equation C.7; Theorem), the
actual low contribution is the sum of original real-target kernel means;
there is no change of source, exponent, mark or pair normalization.
-/
theorem originalArcLowContributionEqRealKernelMeans (r R γ : ℕ) (X u : ℝ) :
    originalArcLowContribution d r R γ X u =
      ∑ b ∈ Icc 1 (H X), originalRealKernelMean d X u b ((r : ℝ) * b / t)
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b) := by
  rw [originalArcLowContributionEqLabelKernel]
  simp only [originalRealKernelMean, originalRealDefectEqPairDefect]

end LambertDigits.Partial
#print axioms LambertDigits.Partial.literalPhaseEqIffDefectDvd
#print axioms LambertDigits.Partial.originalLiteralAcceptedIff
#print axioms LambertDigits.Partial.originalLabelKernelEqArc
#print axioms LambertDigits.Partial.originalArcLowContributionEqLabelKernel
#print axioms LambertDigits.Partial.originalRealDefectEqPairDefect
#print axioms LambertDigits.Partial.originalArcLowContributionEqRealKernelMeans
