import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel

/-!
# Identical notion of normality for the entropy framework

The definitional adapter needs only the identity between cylinders and
digits. The main arithmetic normality theorem is not imported here.
-/

namespace LambertDigits.Foundations.Entropy

/-- The two existing notions of normality count exactly the same digit words. -/
theorem is_normal_iff_preparation {B : ℕ} (hB : 0 < B) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ↔ PrimeGapNormality.BFree.IsNormal B x := by
  simp only [LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal, PrimeGapNormality.BFree.IsNormal,
    LambertDigits.Averages.fract_mem_digitCylinder_iff hB,
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, LambertDigits.Averages.wordCode, one_div]
  rfl

#print axioms is_normal_iff_preparation

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.is_normal_iff_preparation
