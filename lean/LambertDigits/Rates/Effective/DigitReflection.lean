import LambertDigits.Rates.Definitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityDefinitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Irrationality

/-! # Exact finite digit reflection for irrational numbers

`thm:rate`, the final absolute-value assertion. The irrationality
hypothesis removes the endpoints at which canonical terminating digit
expansions have a different complement convention.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Rates
open scoped Classical

namespace LambertDigits.Rates.Effective

/-- `thm:rate`: ordinary canonical normality implies irrationality
through the existing, definitionally identified logarithmic criterion.
-/
theorem irrational_of_canonical_normal {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) : Irrational x :=
  (LambertDigits.Averages.isNormal_imp_isLogNormal
    ((LambertDigits.Foundations.Entropy.is_normal_iff_preparation (by omega : 0 < B) x).mp hx)).irrational hB

/-- `thm:rate`: the reflected floor is the complementary digit
when its argument lies strictly inside the alphabet interval and is irrational.
-/
theorem natural_floor_reflection {B : ℕ} {z : ℝ} (hz : Irrational z)
    (hz0 : 0 ≤ z) (hzB : z < B) :
    ⌊(B : ℝ) - z⌋₊ = B - 1 - ⌊z⌋₊ := by
  have hq : ⌊z⌋₊ < B := (Nat.floor_lt hz0).mpr hzB
  have hlo : (⌊z⌋₊ : ℝ) < z :=
    lt_of_le_of_ne (Nat.floor_le hz0) (Ne.symm (hz.ne_nat _))
  have hhi : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have hc : ((B - 1 - ⌊z⌋₊ : ℕ) : ℝ) = (B : ℝ) - 1 - (⌊z⌋₊ : ℝ) := by
    rw [Nat.cast_sub (by omega : ⌊z⌋₊ ≤ B - 1), Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ (B : ℝ) - z)).mpr
  rw [hc]
  constructor <;> linarith

/-- `thm:rate`: every digit of the negative of an irrational number
is exactly the alphabet complement of its original canonical digit.
-/
theorem digitAt_neg_of_irrational {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (n : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x) n =
      B - 1 - LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x n := by
  have hy : Irrational ((B : ℝ) ^ n * x) := by
    simpa only [Nat.cast_pow] using hx.natCast_mul (pow_ne_zero n (Nat.ne_of_gt hB))
  have hf : Irrational (Int.fract ((B : ℝ) ^ n * x)) := by
    simpa only [Int.fract] using hy.sub_intCast ⌊(B : ℝ) ^ n * x⌋
  have hz : Irrational ((B : ℝ) * Int.fract ((B : ℝ) ^ n * x)) :=
    hf.natCast_mul (Nat.ne_of_gt hB)
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hbound : (B : ℝ) * Int.fract ((B : ℝ) ^ n * x) < B := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hb
  have hfloor := natural_floor_reflection hz (mul_nonneg hb.le (Int.fract_nonneg _)) hbound
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.digitAt
  rw [mul_neg, Int.fract_neg hf.ne_zero]
  convert hfloor using 1 <;> congr 1 <;> ring

/-- `thm:rate`: letterwise complement on the actual finite word type.
-/
def complementWord (B : ℕ) {r : ℕ} (w : Fin r → ℕ) : Fin r → ℕ :=
  fun j => B - 1 - w j

/-- `thm:rate`: every complemented word stays in the digit alphabet.
-/
theorem complementWord_valid {B r : ℕ} (hB : 0 < B) (w : Fin r → ℕ) :
    ∀ j, complementWord B w j < B := by
  intro j
  simp only [complementWord]
  omega

/-- `thm:rate`: complementation is an involution on valid words.
-/
theorem complementWord_involutive {B r : ℕ} (w : Fin r → ℕ)
    (hw : ∀ j, w j < B) : complementWord B (complementWord B w) = w := by
  funext j
  simp only [complementWord]
  have h := hw j
  omega

/-- `thm:rate`: the full canonical word reflects at every position,
without a shift, discarded initial segment, or frequency error.
-/
theorem name_neg_of_irrational {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (r n : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r n =
      complementWord B (name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n) := by
  funext j
  exact digitAt_neg_of_irrational hB hx _

/-- `thm:rate`: a reflected word occurrence is exactly an original
occurrence of its complementary word, including all boundary positions.
-/
theorem name_neg_eq_iff {B r : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (w : Fin r → ℕ) (hw : ∀ j, w j < B) (n : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r n = w ↔
      name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n = complementWord B w := by
  have hv : ∀ j, name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n j < B :=
    fun j => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt hB x _
  rw [name_neg_of_irrational hB hx]
  constructor
  · intro h
    have hh := congrArg (complementWord B) h
    simpa only [complementWord_involutive _ hv] using hh
  · intro h
    rw [h, complementWord_involutive w hw]

#print axioms irrational_of_canonical_normal
#print axioms natural_floor_reflection
#print axioms digitAt_neg_of_irrational
#print axioms name_neg_eq_iff

end LambertDigits.Rates.Effective
