import LambertDigits.Applications.Extensions.LambertCombinationExpansion
import LambertDigits.Applications.Extensions.NormalPowerTransfer

/-! The exact rational denominator removal in Remark.
Only the expressly cited Maxfield transfer remains a literature parameter.
-/
noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the paper's own positive
power-base provider, discharged by the two actual Fourier transfers. -/
theorem powerBaseNormalTransfer : PowerBaseNormalTransfer := by
  intro B h hB hh x
  exact (normalIffPositivePower hB hh x).symm

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), all nontrivial
integer combinations, including the exceptional local value zero. -/
theorem signedLambertIntegerNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (haffine : RationalAffineNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (c1 c2 : ℤ) (hnontrivial : c1 ≠ 0 ∨ c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogarithm q 2) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rw [qLogarithmTwo]
  by_cases hz : c1 + c2 = 0
  · exact signedLambertDegenerateNormalIff hAS haffine powerBaseNormalTransfer
      hB q hq c1 c2 hnontrivial hz
  · rcases hq with rfl | rfl
    · simpa only [Bool.false_eq_true, if_false] using
        signedLambertNondegenerateNormal hAS false hB c1 c2 hz
    · simpa only [if_true] using
        signedLambertNondegenerateNormal hAS true hB c1 c2 hz

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), a concrete
positive common denominator for two rational coefficients. -/
theorem rationalPairCommonDenominator (c1 c2 : ℚ) :
    ∃ (d : ℕ) (a b : ℤ), 0 < d ∧
      (d : ℚ) * c1 = a ∧ (d : ℚ) * c2 = b ∧
      ((c1 ≠ 0 ∨ c2 ≠ 0) → (a ≠ 0 ∨ b ≠ 0)) := by
  let d : ℕ := c1.den * c2.den
  let a : ℤ := c1.num * (c2.den : ℤ)
  let b : ℤ := c2.num * (c1.den : ℤ)
  have hd : 0 < d := Nat.mul_pos c1.pos c2.pos
  have hd1 : (c1.den : ℚ) ≠ 0 := by exact_mod_cast c1.den_nz
  have hd2 : (c2.den : ℚ) ≠ 0 := by exact_mod_cast c2.den_nz
  have h1 : (d : ℚ) * c1 = a := by
    dsimp [d, a]
    conv_lhs => rhs; rw [← c1.num_div_den]
    push_cast
    field_simp
  have h2 : (d : ℚ) * c2 = b := by
    dsimp [d, b]
    conv_lhs => rhs; rw [← c2.num_div_den]
    push_cast
    field_simp
  refine ⟨d, a, b, hd, h1, h2, ?_⟩
  intro hnonzero
  by_contra hboth
  push_neg at hboth
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc1 : c1 = 0 := (mul_eq_zero.mp (h1.trans (by simp [hboth.1]))).resolve_left hdq
  have hc2 : c2 = 0 := (mul_eq_zero.mp (h2.trans (by simp [hboth.2]))).resolve_left hdq
  rcases hnonzero with h | h <;> contradiction

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), all nontrivial
rational combinations of the two literal signed series. The only remaining
parameter is the exact rational-affine theorem expressly cited in Lemma.
-/
theorem signedLambertRationalNormalIff
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (haffine : RationalAffineNormalTransfer)
    {B : ℕ} (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ))
    (c1 c2 : ℚ) (hnontrivial : c1 ≠ 0 ∨ c2 ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogarithm q 2) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  obtain ⟨d, a, b, hd, h1, h2, hab⟩ := rationalPairCommonDenominator c1 c2
  have h1r : (d : ℝ) * (c1 : ℝ) = a := by exact_mod_cast h1
  have h2r : (d : ℝ) * (c2 : ℝ) = b := by exact_mod_cast h2
  have heq : (d : ℝ) *
      ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogarithm q 2) =
      (a : ℝ) * signedErdosBorwein q + (b : ℝ) * qLogarithm q 2 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1r, h2r]
  have ht := haffine B hB
    ((c1 : ℝ) * signedErdosBorwein q + (c2 : ℝ) * qLogarithm q 2)
    (d : ℚ) 0 (by exact_mod_cast hd.ne')
  simp only [Rat.cast_natCast, Rat.cast_zero, add_zero, heq] at ht
  exact ht.symm.trans (signedLambertIntegerNormalIff hAS haffine hB q hq a b
    (hab hnontrivial))

end LambertDigits.Applications.Extensions
