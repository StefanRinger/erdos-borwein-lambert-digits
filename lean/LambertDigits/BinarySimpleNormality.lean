import LambertDigits.Binary.SimpleNormality

/-! # The binary main theorem: failure of simple normality

The two strengthened negative clauses of  `thm:main-binary`
(Theorem A), follow from the existing natural zero-digit laws.
-/

namespace LambertDigits

/-- Simple normality in an integer base: each canonical digit has
natural frequency `1 / B` ( `thm:main-binary`, Theorem A).
-/
abbrev isSimplyNormal (B : ℕ) (x : ℝ) : Prop :=
  LambertDigits.Digits.Foundation.BinaryObstruction.IsSimplyNormal B x

/-- `thm:main-binary` (Theorem A): both binary Lambert series
fail simple normality. The natural zero-digit limits are separated
from one half by the established probability certificates.
-/
theorem binary_not_simply_normal :
    (¬ isSimplyNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬ isSimplyNormal 2 LambertDigits.Digits.Laws.qTwo) :=
  ⟨LambertDigits.Binary.SimpleNormality.erdosBorwein_two_not_simply_normal,
    LambertDigits.Binary.SimpleNormality.primeFactor_two_not_simply_normal⟩

end LambertDigits

#print axioms LambertDigits.isSimplyNormal
#print axioms LambertDigits.binary_not_simply_normal
