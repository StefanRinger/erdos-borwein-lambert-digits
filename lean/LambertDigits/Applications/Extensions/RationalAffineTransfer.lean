import LambertDigits.Applications.Extensions.Assumptions

/-! The elementary affine step in the corresponding statement(a). Only Maxfield's rational
multiplication statement is retained as a literature parameter. The
integer translation and rational denominator argument are proved here
for the actual canonical word counts.
-/

noncomputable section
namespace LambertDigits.Applications.Extensions

/-- Paper: lem:normal-transfers (Lemma A.3(a)), integer translation
preserves each actual canonical word, with no change of positions. -/
theorem wordAtIntegerTranslation (B r : ℕ) (x : ℝ) (z : ℤ) (n : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r (x + (z : ℝ)) n =
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n := by
  have hz : (B : ℝ) ^ n * (z : ℝ) = (((B : ℤ) ^ n * z : ℤ) : ℝ) := by
    push_cast
    rfl
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.wordAt
  rw [mul_add, hz, Int.fract_add_intCast]

/-- Paper: lem:normal-transfers (Lemma A.3(a)), the paper's elementary
integer-translation equivalence for all canonical word frequencies. -/
theorem integerTranslationNormalIff (B : ℕ) (x : ℝ) (z : ℤ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (x + (z : ℝ)) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  simp only [LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal, wordAtIntegerTranslation]

/-- Paper: lem:normal-transfers (Lemma A.3(a)), the full rational-affine
transfer follows from the cited rational multiplication statement alone.
The positive denominator of the translation is cleared explicitly. -/
theorem rationalAffineNormalTransfer
    (hmul : RationalMultiplicationNormalTransfer) :
    RationalAffineNormalTransfer := by
  intro B hB x a b ha
  have hd : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have hda : (b.den : ℚ) * a ≠ 0 := mul_ne_zero hd ha
  have hbq : (b.den : ℚ) * b = (b.num : ℚ) := by
    simpa only [mul_comm] using (eq_div_iff hd).mp b.num_div_den.symm
  have hbr : (b.den : ℝ) * (b : ℝ) = (b.num : ℝ) := by
    exact_mod_cast hbq
  have hvalue : (b.den : ℝ) * ((a : ℝ) * x + (b : ℝ)) =
      (((b.den : ℚ) * a : ℚ) : ℝ) * x + (b.num : ℝ) := by
    push_cast
    rw [mul_add, ← mul_assoc, hbr]
  calc
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x + (b : ℝ)) ↔
        LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
          ((b.den : ℝ) * ((a : ℝ) * x + (b : ℝ))) := by
      simpa only [Rat.cast_natCast] using
        (hmul B hB ((a : ℝ) * x + (b : ℝ)) (b.den : ℚ) hd).symm
    _ ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        ((((b.den : ℚ) * a : ℚ) : ℝ) * x + (b.num : ℝ)) := by
      rw [hvalue]
    _ ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        ((((b.den : ℚ) * a : ℚ) : ℝ) * x) :=
      integerTranslationNormalIff B _ b.num
    _ ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := hmul B hB x ((b.den : ℚ) * a) hda

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.wordAtIntegerTranslation
#print axioms LambertDigits.Applications.Extensions.integerTranslationNormalIff
#print axioms LambertDigits.Applications.Extensions.rationalAffineNormalTransfer
