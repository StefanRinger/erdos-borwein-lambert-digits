import LambertDigits.Foundations.Analytic.SignedOriginalKernelUniform
import LambertDigits.Partial.OriginalLowLabels

noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalSignedPairDefect (r : ℕ) (n : ℕ) (b : ℤ) : ℤ :=
  (d.exponent (signedSource n b) : ℤ) - d.exponent n - (r:ℤ)*b

def originalSignedLiteralWeight (r R γ : ℕ) (b : ℤ) (n : ℕ) : ℂ :=
  if 0<(n:ℤ)+b ∧ acceptedOriginalLabels c t r R γ
      (d.literalMarkLabel r n) (d.literalMarkLabel r (signedSource n b))
    then 1 else 0

def originalSignedLowContribution (r R γ : ℕ) (X u : ℝ) : ℂ :=
  ∑ b∈nonzeroSignedGaps (H X), sourcesMean u (fun n =>
    if 0<(n:ℤ)+b ∧ originalClass d r R γ n ∧
        originalClass d r R γ (signedSource n b)
    then LambertDigits.Additive.arcResidueKernel t (L₀ X) (originalSignedPairDefect d r n b)
    else 0)

/-- Paper: eq:res-low-weighted (Equation C.12), the original signed
pair indicator keeps both actual nonzero unit marks and the common phase. -/
theorem originalSignedLiteralWeightNorm (r R γ : ℕ) (b : ℤ) (n : ℕ) :
    ‖originalSignedLiteralWeight d r R γ b n‖≤1 := by
  unfold originalSignedLiteralWeight
  split_ifs <;> norm_num

/-- Paper: eq:res-low-weighted (Equation C.12), actual phase equality
is exactly divisibility of the signed original exponent defect. -/
theorem literalSignedPhaseEqIffDefectDvd (r n : ℕ) (b : ℤ)
    (hpos : 0≤(n:ℤ)+b) :
    (d.literalMarkLabel r n).2 =
        (d.literalMarkLabel r (signedSource n b)).2 ↔
      (t:ℤ) ∣ originalSignedPairDefect d r n b := by
  change Int.ModEq (t:ℤ) ((d.exponent n:ℤ)-(r:ℤ)*n)
    ((d.exponent (signedSource n b):ℤ)-(r:ℤ)*(signedSource n b)) ↔ _
  rw [Int.modEq_iff_dvd]
  have hs : (signedSource n b : ℤ) = (n:ℤ)+b := by
    exact Int.toNat_of_nonneg hpos
  have he : ((d.exponent (signedSource n b):ℤ)-(r:ℤ)*(signedSource n b)) -
      ((d.exponent n:ℤ)-(r:ℤ)*n) = originalSignedPairDefect d r n b := by
    rw [hs]
    unfold originalSignedPairDefect
    ring
  rw [he]

/-- Paper: eq:res-low-weighted (Equation C.12), the full signed
arc kernel equals the original joint-label kernel pointwise. -/
theorem originalSignedLabelKernelEqArc (r R γ n : ℕ) (b : ℤ) (L : ℝ) :
    originalSignedLiteralWeight d r R γ b n *
      kernel L (originalSignedRealDefect d r b n) =
    if 0<(n:ℤ)+b ∧ originalClass d r R γ n ∧
        originalClass d r R γ (signedSource n b)
    then LambertDigits.Additive.arcResidueKernel t L (originalSignedPairDefect d r n b)
    else 0 := by
  have harg : ((originalSignedPairDefect d r n b:ℤ):ℝ)/(t:ℝ) =
      originalSignedRealDefect d r b n := by
    unfold originalSignedPairDefect originalSignedRealDefect
    push_cast
    ring
  by_cases hpos : 0<(n:ℤ)+b
  · have haccept : acceptedOriginalLabels c t r R γ
        (d.literalMarkLabel r n) (d.literalMarkLabel r (signedSource n b)) ↔
        originalClass d r R γ n ∧ originalClass d r R γ (signedSource n b) ∧
          (t:ℤ) ∣ originalSignedPairDefect d r n b := by
      unfold acceptedOriginalLabels
      rw [literalSignedPhaseEqIffDefectDvd d r n b hpos.le]
      change (d.unitMark n≠0 ∧ d.unitMark n%((c^r)^R:ℕ)=γ ∧
        d.unitMark (signedSource n b)≠0 ∧
        d.unitMark (signedSource n b)%((c^r)^R:ℕ)=γ ∧
        (t:ℤ)∣originalSignedPairDefect d r n b) ↔ _
      unfold originalClass
      tauto
    unfold originalSignedLiteralWeight
    rw [haccept]
    unfold LambertDigits.Additive.arcResidueKernel
    rw [harg]
    by_cases hn : originalClass d r R γ n <;>
      by_cases hm : originalClass d r R γ (signedSource n b) <;>
      by_cases hd : (t:ℤ) ∣ originalSignedPairDefect d r n b <;>
      simp [hpos, hn, hm, hd]
  · simp [originalSignedLiteralWeight, hpos]

/-- Paper: eq:res-low-weighted (Equation C.12), the actual Low term
is the full two-sided original kernel sum with both actual mark indicators. -/
theorem originalSignedLowEqLiteralKernel (r R γ : ℕ) (X u : ℝ) :
    originalSignedLowContribution d r R γ X u =
      originalSignedKernelSum d r X u (H X) (originalSignedLiteralWeight d r R γ) := by
  unfold originalSignedLowContribution originalSignedKernelSum originalSignedKernelMean
  simp_rw [originalSignedLabelKernelEqArc]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalSignedLiteralWeightNorm
#print axioms LambertDigits.Foundations.Analytic.literalSignedPhaseEqIffDefectDvd
#print axioms LambertDigits.Foundations.Analytic.originalSignedLabelKernelEqArc
#print axioms LambertDigits.Foundations.Analytic.originalSignedLowEqLiteralKernel
