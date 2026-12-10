import LambertDigits.NumberFields.Words.RationalMultiplication
import LambertDigits.Distribution.SignedLambert

/-! # Rational normality transfers and signed Lambert combinations

The rational multiplication and affine transfers use the proved translation
Gram argument. The signed-series conclusions instantiate the existing
assembly with this proof and retain its literal series and quantifiers.
-/
noncomputable section
open scoped BigOperators
namespace LambertDigits

/-- `lem:normal-transfers`: every nonzero rational multiplier preserves
normality in every integer base at least two, in both directions.
-/
theorem normal_rational_multiplication_iff {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ) (a : ℚ) (ha : a ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x :=
  LambertDigits.NumberFields.Words.normal_rational_mul_iff hB x a ha

/-- `lem:normal-transfers`: the full rational-affine equivalence,
including arbitrary rational translations and either sign of the multiplier.
-/
theorem normal_rational_affine_iff {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ) (a b : ℚ) (ha : a ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x + (b : ℝ)) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x :=
  LambertDigits.NumberFields.Words.rationalAffineNormalTransfer B hB x a b ha

/-- `lem:normal-transfers`: the positive-power base equivalence,
using the existing proved Fourier transfer.
-/
theorem normal_positive_power_base_iff {B r : ℕ} (hB : 2 ≤ B)
    (hr : 1 ≤ r) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (B ^ r) x ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x :=
  LambertDigits.Applications.Extensions.powerBaseNormalTransfer B r hB hr x

/-- `rem:signed-lambert-combinations`: every nontrivial rational
combination of the two literal signed series, with all transfer inputs proved.
-/
theorem signed_lambert_rational_normal_iff {B : ℕ} (hB : 2 ≤ B)
    (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (c1 c2 : ℚ) (hnontrivial : c1 ≠ 0 ∨ c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * LambertDigits.Applications.Extensions.signedErdosBorwein q +
        (c2 : ℝ) * LambertDigits.Applications.Extensions.qLogarithm q 2) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r :=
  LambertDigits.Distribution.signedLambertRationalNormalIff
    LambertDigits.NumberFields.Words.rationalMultiplicationNormalTransfer hB q hq c1 c2 hnontrivial

/-- `rem:signed-lambert-combinations`: both shifted q-logarithm
families, for either signed base and every shift including zero.
-/
theorem signed_lambert_shift_normal_iff {B : ℕ} (hB : 2 ≤ B)
    (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) (r : ℕ) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (LambertDigits.Applications.Extensions.qLogarithm q (1 - (q ^ r)⁻¹)) ↔
        ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (LambertDigits.Applications.Extensions.qLogarithm q (1 + (q ^ r)⁻¹)) ↔
        ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) :=
  LambertDigits.Distribution.signedLambertShiftNormalIff
    LambertDigits.NumberFields.Words.rationalMultiplicationNormalTransfer hB q hq r

/-- `rem:signed-lambert-combinations`: the literal hyperbolic-cosecant
series has the same exact integer-base normality criterion.
-/
theorem hyperbolic_cosecant_normal_iff {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (Real.sinh ((n : ℕ) * Real.log (B : ℝ)))⁻¹) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r :=
  LambertDigits.Distribution.cschLambertNormalIff
    LambertDigits.NumberFields.Words.rationalMultiplicationNormalTransfer hB

/-- `rem:signed-lambert-combinations`: the complete printed remark,
with the fully active arithmetic theorem and rational normality transfers
proved and instantiated.
-/
theorem signed_lambert_remark : LambertDigits.Applications.Extensions.SignedLambertRemark :=
  LambertDigits.Distribution.signedLambertRemark LambertDigits.NumberFields.Words.rationalMultiplicationNormalTransfer

#print axioms normal_rational_multiplication_iff
#print axioms normal_rational_affine_iff
#print axioms normal_positive_power_base_iff
#print axioms signed_lambert_rational_normal_iff
#print axioms signed_lambert_shift_normal_iff
#print axioms hyperbolic_cosecant_normal_iff
#print axioms signed_lambert_remark
end LambertDigits
