import LambertDigits.Applications.Extensions.LambertCombinationConclusion
import LambertDigits.Applications.Extensions.RationalAffineTransfer
import LambertDigits.Distribution.FullyActive

/-! Full Remark with the fully active AS provider discharged.
Only the precise rational-multiplication theorem expressly cited from Maxfield
in Lemma remains a literature parameter. The paper-proved translation
step is discharged by rationalAffineNormalTransfer. The E(B)/Lq(2) results supply the components.
-/

noncomputable section
open scoped BigOperators
namespace LambertDigits.Distribution

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), every nontrivial
rational combination at the original signed argument. Source declaration: LambertDigits.Applications.Natural.erdosBorweinNormalIff.
-/
theorem signedLambertRationalNormalIff
    (hMaxfield : LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (c1 c2 : ℚ) (hnontrivial : c1 ≠ 0 ∨ c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * LambertDigits.Applications.Extensions.signedErdosBorwein q +
        (c2 : ℝ) * LambertDigits.Applications.Extensions.qLogarithm q 2) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r :=
  LambertDigits.Applications.Extensions.signedLambertRationalNormalIff theoremAS_fullyActive
    (LambertDigits.Applications.Extensions.rationalAffineNormalTransfer hMaxfield) hB q hq c1 c2 hnontrivial

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the complete
shift families with both signs and r=0 included.
-/
theorem signedLambertShiftNormalIff
    (hMaxfield : LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (r : ℕ) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Extensions.qLogarithm q (1 - (q ^ r)⁻¹)) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Extensions.qLogarithm q (1 + (q ^ r)⁻¹)) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) :=
  LambertDigits.Applications.Extensions.signedLambertShiftNormalIff theoremAS_fullyActive (LambertDigits.Applications.Extensions.rationalAffineNormalTransfer hMaxfield) hB q hq r

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the original
hyperbolic-cosecant series, via the single full combination (1,1).
-/
theorem cschLambertNormalIff
    (hMaxfield : LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (Real.sinh ((n : ℕ) * Real.log (B : ℝ)))⁻¹) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r :=
  LambertDigits.Applications.Extensions.cschLambertNormalIff theoremAS_fullyActive (LambertDigits.Applications.Extensions.rationalAffineNormalTransfer hMaxfield) hB

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), its full literal
conclusion. All paper-proved inputs and the AS provider are discharged;
Maxfield's expressly cited rational-multiplication theorem remains as the exact
literature parameter.
-/
theorem signedLambertRemark
    (hMaxfield : LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer) :
    LambertDigits.Applications.Extensions.SignedLambertRemark :=
  LambertDigits.Applications.Extensions.signedLambertRemark theoremAS_fullyActive
    (LambertDigits.Applications.Extensions.rationalAffineNormalTransfer hMaxfield)

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.signedLambertRationalNormalIff
#print axioms LambertDigits.Distribution.signedLambertShiftNormalIff
#print axioms LambertDigits.Distribution.cschLambertNormalIff
#print axioms LambertDigits.Distribution.signedLambertRemark
