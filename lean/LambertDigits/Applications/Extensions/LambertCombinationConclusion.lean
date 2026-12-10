import LambertDigits.Applications.Extensions.LambertRationalCombinations
import LambertDigits.Applications.Extensions.LambertShiftIdentities

/-! # The complete literal signed Lambert remark

The first section records the finite correction
terms as actual rational sums for each signed integer base. The closed
series identities and rational-combination criterion are then assembled.
Only Maxfield's explicitly cited RationalAffineNormalTransfer remains a
literature parameter. The fully active AS provider can be discharged in
LambertDigits.Distribution; neither a power-base assumption nor an expansion assumption
remains in this final head.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the actual finite
minus-denominator correction, formed in the rational numbers. -/
def rationalMinusShiftCorrection (q : ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 r, 1 / (q ^ j - 1)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the actual finite
plus-denominator correction, also formed in the rational numbers. -/
def rationalPlusShiftCorrection (q : ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 r, 1 / (q ^ j + 1)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), no rationality
assertion is implicit: the real minus correction equals this precise Rat sum. -/
theorem rationalMinusShiftCorrectionCast (q : ℚ) (r : ℕ) :
    (rationalMinusShiftCorrection q r : ℝ) =
      ∑ j ∈ Icc 1 r, 1 / ((q : ℝ) ^ j - 1) := by
  simp only [rationalMinusShiftCorrection, Rat.cast_sum, Rat.cast_div,
    Rat.cast_one, Rat.cast_sub, Rat.cast_pow]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the corresponding
precise Rat sum for the plus correction. -/
theorem rationalPlusShiftCorrectionCast (q : ℚ) (r : ℕ) :
    (rationalPlusShiftCorrection q r : ℝ) =
      ∑ j ∈ Icc 1 r, 1 / ((q : ℝ) ^ j + 1) := by
  simp only [rationalPlusShiftCorrection, Rat.cast_sum, Rat.cast_div,
    Rat.cast_one, Rat.cast_add, Rat.cast_pow]

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), either signed
integer base is represented by its exact rational value. -/
theorem existsRationalSignedBase (B : ℕ) (q : ℝ)
    (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    ∃ a : ℚ, (a : ℝ) = q := by
  rcases hq with rfl | rfl
  · exact ⟨(B : ℚ), by simp⟩
  · exact ⟨-(B : ℚ), by simp⟩

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the original
minus shift is an explicit nonzero rational scaling and rational translation
of the literal signed EB value, for both signs and every r≥0. -/
theorem qLogarithmMinusShiftRationalIdentity {B : ℕ} (hB : 2 ≤ B)
    (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (a : ℚ) (ha : (a : ℝ) = q) (r : ℕ) :
    qLogarithm q (1 - (q ^ r)⁻¹) =
      ((-1 : ℚ) : ℝ) * signedErdosBorwein q +
        (rationalMinusShiftCorrection a r : ℝ) := by
  have hqabs : 1 < |q| := by
    rcases hq with rfl | rfl <;>
      simpa only [abs_neg, abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))] using
        (show (1 : ℝ) < B by exact_mod_cast (by omega : 1 < B))
  rw [rationalMinusShiftCorrectionCast, ha, Rat.cast_neg, Rat.cast_one, neg_one_mul]
  exact qLogarithmMinusShiftIdentity hqabs r

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the original
plus shift is the literal q-log value at two translated by the negative
of its actual rational finite correction. -/
theorem qLogarithmPlusShiftRationalIdentity {B : ℕ} (hB : 2 ≤ B)
    (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (a : ℚ) (ha : (a : ℝ) = q) (r : ℕ) :
    qLogarithm q (1 + (q ^ r)⁻¹) =
      ((1 : ℚ) : ℝ) * qLogarithm q 2 +
        ((-rationalPlusShiftCorrection a r : ℚ) : ℝ) := by
  have hqabs : 1 < |q| := by
    rcases hq with rfl | rfl <;>
      simpa only [abs_neg, abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))] using
        (show (1 : ℝ) < B by exact_mod_cast (by omega : 1 < B))
  rw [Rat.cast_neg, rationalPlusShiftCorrectionCast, ha, Rat.cast_one, one_mul]
  simpa only [sub_eq_add_neg] using qLogarithmPlusShiftIdentity hqabs r

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the two entire
families L_q(1±q^(-r)), with the rational corrections explicitly discharged.
The finite corrections include the empty correction at r=0. -/
theorem signedLambertShiftNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (haffine : RationalAffineNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (r : ℕ) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogarithm q (1 - (q ^ r)⁻¹)) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogarithm q (1 + (q ^ r)⁻¹)) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s) := by
  have hEB : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (signedErdosBorwein q) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s := by
    simpa only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero] using
      signedLambertRationalNormalIff hAS haffine hB q hq 1 0 (Or.inl one_ne_zero)
  have hL : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogarithm q 2) ↔
      ¬ ∃ s : ℕ, 1 ≤ s ∧ B = 2 ^ s := by
    simpa only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, zero_add] using
      signedLambertRationalNormalIff hAS haffine hB q hq 0 1 (Or.inr one_ne_zero)
  obtain ⟨a, ha⟩ := existsRationalSignedBase B q hq
  constructor
  · have ht := haffine B hB (signedErdosBorwein q) (-1)
      (rationalMinusShiftCorrection a r) (by norm_num)
    rw [← qLogarithmMinusShiftRationalIdentity hB q hq a ha r] at ht
    exact ht.trans hEB
  · have ht := haffine B hB (qLogarithm q 2) 1
      (-rationalPlusShiftCorrection a r) one_ne_zero
    rw [← qLogarithmPlusShiftRationalIdentity hB q hq a ha r] at ht
    exact ht.trans hL

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the actual
hyperbolic-cosecant series. It is the single coefficient combination
c1=c2=1; no normality-of-a-sum principle is used. -/
theorem cschLambertNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (haffine : RationalAffineNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ+, (Real.sinh ((n : ℕ) * Real.log (B : ℝ)))⁻¹) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  have hBR : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  rw [cschLambertIdentity hBR]
  simpa only [Rat.cast_one, one_mul] using
    signedLambertRationalNormalIff hAS haffine hB (B : ℝ) (Or.inl rfl)
      1 1 (Or.inl one_ne_zero)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the full literal
statement: every nontrivial rational signed combination, both shifted
q-log families for all r≥0, and the hyperbolic-cosecant series. Only the
expressly cited Maxfield rational-affine transfer is a literature input. -/
theorem signedLambertRemark
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (haffine : RationalAffineNormalTransfer) :
    SignedLambertRemark := by
  intro B hB q hq
  exact ⟨signedLambertRationalNormalIff hAS haffine hB q hq,
    signedLambertShiftNormalIff hAS haffine hB q hq,
    cschLambertNormalIff hAS haffine hB⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.rationalMinusShiftCorrectionCast
#print axioms LambertDigits.Applications.Extensions.rationalPlusShiftCorrectionCast
#print axioms LambertDigits.Applications.Extensions.existsRationalSignedBase
#print axioms LambertDigits.Applications.Extensions.qLogarithmMinusShiftRationalIdentity
#print axioms LambertDigits.Applications.Extensions.qLogarithmPlusShiftRationalIdentity
#print axioms LambertDigits.Applications.Extensions.signedLambertShiftNormalIff
#print axioms LambertDigits.Applications.Extensions.cschLambertNormalIff
#print axioms LambertDigits.Applications.Extensions.signedLambertRemark
