import LambertDigits.Foundations.Analytic.Assumptions
import LambertDigits.Foundations.Analytic.MatrixProgressions
import LambertDigits.Applications.Extensions.NormalPowerTransfer
import LambertDigits.Applications.Extensions.RationalAffineTransfer

/-! The exact elementary scalar transfers of
Lemma together with the actual general matrix time classes.
Only Maxfield's cited rational multiplication remains a parameter.
-/
noncomputable section
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:normal-transfers (Lemma A.3(a)), integer translation
preserves each actual canonical word at the same position.
-/
alias wordAtIntegerTranslation := LambertDigits.Applications.Extensions.wordAtIntegerTranslation

/-- Paper: lem:normal-transfers (Lemma A.3(a)), the paper's proved
integer-translation equivalence, with no literature parameter.
-/
alias integerTranslationNormalIff := LambertDigits.Applications.Extensions.integerTranslationNormalIff

/-- Paper: lem:normal-transfers (Lemma A.3(a)), the proved rational
affine adapter with precisely Maxfield's rational multiplication as input.
-/
alias rationalAffineNormalTransfer := LambertDigits.Applications.Extensions.rationalAffineNormalTransfer

/-- Paper: lem:normal-transfers (Lemma A.3(a)), the literal rational
affine equivalence, with the original x on the left. Only the cited
rational multiplication theorem remains a parameter; the translation
and denominator steps have already been proved.
Source declaration: LambertDigits.Applications.Extensions.rationalAffineNormalTransfer.
-/
theorem rationalAffineNormalIff
    (hMaxfield : LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ) (r s : ℚ) (hr : r ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((r : ℝ) * x + (s : ℝ)) :=
  (LambertDigits.Applications.Extensions.rationalAffineNormalTransfer hMaxfield B hB x r s hr).symm

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the proved forward
positive-base-power direction, with no literature parameter.
-/
alias normalInPositivePower := LambertDigits.Applications.Extensions.normalInPositivePower

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the proved reverse
positive-base-power direction, combining all original time classes.
-/
alias normalOfPositivePower := LambertDigits.Applications.Extensions.normalOfPositivePower

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the full equivalence
for every real x and every positive integer base exponent.
-/
alias normalIffPositivePower := LambertDigits.Applications.Extensions.normalIffPositivePower

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.wordAtIntegerTranslation
#print axioms LambertDigits.Foundations.Analytic.integerTranslationNormalIff
#print axioms LambertDigits.Foundations.Analytic.rationalAffineNormalTransfer
#print axioms LambertDigits.Foundations.Analytic.rationalAffineNormalIff
#print axioms LambertDigits.Foundations.Analytic.normalInPositivePower
#print axioms LambertDigits.Foundations.Analytic.normalOfPositivePower
#print axioms LambertDigits.Foundations.Analytic.normalIffPositivePower
