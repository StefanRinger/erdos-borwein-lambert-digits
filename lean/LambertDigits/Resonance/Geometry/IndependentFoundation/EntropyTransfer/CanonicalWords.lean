import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.WordSubadditivity
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Literal floor words and canonical finite digit vectors

The elementary identities connect word codes and digit vectors.
-/

open Finset Real

namespace LambertDigits.Digits.Foundation.EntropyTransfer

/-- First base-`B` digit of `y`: `⌊B · fract y⌋`. -/
noncomputable def digit (B : ℕ) (y : ℝ) : ℕ := ⌊(B : ℝ) * Int.fract y⌋₊

/-- Integer code `⌊B^R · fract y⌋ ∈ {0, …, B^R - 1}` of the length-`R` word read from `y`.
For `y = B^m x` it is the paper's `code_{B^R}(T_B^m x)`. -/
noncomputable def wordCode (B R : ℕ) (y : ℝ) : ℕ := ⌊(B : ℝ) ^ R * Int.fract y⌋₊

/-- The first digit lies in the base alphabet (paper the relevant section).
-/
theorem digit_lt {B : ℕ} (hB : 0 < B) (y : ℝ) : digit B y < B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  unfold digit
  rw [Nat.floor_lt (mul_nonneg hB'.le (Int.fract_nonneg y))]
  calc (B : ℝ) * Int.fract y < (B : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one y) hB'
    _ = B := mul_one _

/-- A word code lies in the alphabet of length-`R` words (paper the relevant section).
-/
theorem wordCode_lt {B : ℕ} (hB : 0 < B) (R : ℕ) (y : ℝ) : wordCode B R y < B ^ R := by
  have hF : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast hB) R
  unfold wordCode
  rw [Nat.floor_lt (mul_nonneg hF.le (Int.fract_nonneg y))]
  push_cast
  calc (B : ℝ) ^ R * Int.fract y < (B : ℝ) ^ R * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one y) hF
    _ = (B : ℝ) ^ R := mul_one _

/-- The empty word has code zero (paper the relevant section).
-/
theorem wordCode_zero (B : ℕ) (y : ℝ) : wordCode B 0 y = 0 := by
  unfold wordCode
  rw [pow_zero, one_mul]
  exact Nat.floor_eq_zero.mpr (Int.fract_lt_one y)

/-- `fract (B y) = B · fract y - (first digit of y)`. -/
theorem fract_mul_eq (B : ℕ) (y : ℝ) :
    Int.fract ((B : ℝ) * y) = (B : ℝ) * Int.fract y - digit B y := by
  have hnn : 0 ≤ (B : ℝ) * Int.fract y := mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg y)
  have h1 : (B : ℝ) * y = (B : ℝ) * Int.fract y + (((B : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  rw [h1, Int.fract_add_intCast, ← Int.self_sub_floor ((B : ℝ) * Int.fract y),
    ← natCast_floor_eq_intCast_floor hnn]
  rfl

/-- Peeling off the first digit: `code_{R+1}(y) = z₁(y) B^R + code_R(B y)`. -/
theorem wordCode_succ (B R : ℕ) (y : ℝ) :
    wordCode B (R + 1) y = digit B y * B ^ R + wordCode B R ((B : ℝ) * y) := by
  have hnn : 0 ≤ (B : ℝ) ^ R * Int.fract ((B : ℝ) * y) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg B) R) (Int.fract_nonneg _)
  have key : (B : ℝ) ^ (R + 1) * Int.fract y =
      (B : ℝ) ^ R * Int.fract ((B : ℝ) * y) + ((digit B y * B ^ R : ℕ) : ℝ) := by
    rw [fract_mul_eq]
    push_cast
    ring
  unfold wordCode
  rw [key, Nat.floor_add_natCast hnn]
  ring

/-- The `R`-word code is determined by the first digits of `y, B y, …, B^{R-1} y`. -/
theorem wordCode_eq_of_digit_eq (B : ℕ) : ∀ (R : ℕ) (x y : ℝ),
    (∀ j < R, digit B ((B : ℝ) ^ j * x) = digit B ((B : ℝ) ^ j * y)) →
    wordCode B R x = wordCode B R y
  | 0, x, y, _ => by simp [wordCode_zero]
  | R + 1, x, y, h => by
    rw [wordCode_succ, wordCode_succ]
    have h0 := h 0 (Nat.succ_pos R)
    simp only [pow_zero, one_mul] at h0
    rw [h0, wordCode_eq_of_digit_eq B R ((B : ℝ) * x) ((B : ℝ) * y) ?_]
    intro j hj
    have hj' := h (j + 1) (by omega)
    rwa [pow_succ, mul_assoc, mul_assoc] at hj'

/-- Dividing a nonempty word code by its tail base power recovers the first digit. -/
theorem wordCode_succ_div {B : ℕ} (hB : 0 < B) (R : ℕ) (x : ℝ) :
    wordCode B (R + 1) x / B ^ R = digit B x := by
  rw [wordCode_succ, add_comm, Nat.add_mul_div_right _ _ (pow_pos hB R),
    Nat.div_eq_of_lt (wordCode_lt hB R _), zero_add]

/-- Taking the remainder of a word code recovers its tail word code. -/
theorem wordCode_succ_mod {B : ℕ} (hB : 0 < B) (R : ℕ) (x : ℝ) :
    wordCode B (R + 1) x % B ^ R = wordCode B R ((B : ℝ) * x) := by
  rw [wordCode_succ, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (wordCode_lt hB R _)]

/-- Equality of word codes forces equality of every constituent digit. -/
theorem digit_eq_of_wordCode_eq {B : ℕ} (hB : 0 < B) :
    ∀ R : ℕ, ∀ x y : ℝ, wordCode B R x = wordCode B R y →
      ∀ j < R, digit B ((B : ℝ) ^ j * x) = digit B ((B : ℝ) ^ j * y)
  | 0, _, _, _, _, hj => by omega
  | R + 1, x, y, h, j, hj => by
    cases j with
    | zero =>
      have hd := congrArg (fun n : ℕ => n / B ^ R) h
      simpa only [wordCode_succ_div hB, pow_zero, one_mul] using hd
    | succ j =>
      have ht := congrArg (fun n : ℕ => n % B ^ R) h
      rw [wordCode_succ_mod hB, wordCode_succ_mod hB] at ht
      have hd := digit_eq_of_wordCode_eq hB R ((B : ℝ) * x) ((B : ℝ) * y)
        ht j (by omega)
      simpa only [pow_succ, mul_assoc] using hd

/-- Word-code equality is exactly equality of all digits in the finite word. -/
theorem wordCode_eq_iff_digit_eq {B : ℕ} (hB : 0 < B) (R : ℕ) (x y : ℝ) :
    wordCode B R x = wordCode B R y ↔
      ∀ j < R, digit B ((B : ℝ) ^ j * x) = digit B ((B : ℝ) ^ j * y) :=
  ⟨digit_eq_of_wordCode_eq hB R x y, wordCode_eq_of_digit_eq B R x y⟩

/-- The canonical base-`B` digit sequence, indexed from the first digit by zero. -/
noncomputable def canonicalDigits {B : ℕ} (hB : 0 < B) (x : ℝ) : ℕ → Fin B :=
  fun j => ⟨digit B ((B : ℝ) ^ j * x), digit_lt hB _⟩

/-- Equality of canonical finite words is exactly equality of their integer codes. -/
theorem wordAt_canonical_eq_iff {B : ℕ} (hB : 0 < B) (R : ℕ) (x y : ℝ) :
    wordAt (canonicalDigits hB x) 0 R = wordAt (canonicalDigits hB y) 0 R ↔
      wordCode B R x = wordCode B R y := by
  rw [wordCode_eq_iff_digit_eq hB]
  constructor
  · intro h j hj
    have hh := congrArg Fin.val (congrFun h ⟨j, hj⟩)
    simpa only [wordAt, canonicalDigits, zero_add] using hh
  · intro h
    funext j
    apply Fin.ext
    simpa only [wordAt, canonicalDigits, zero_add] using h j j.isLt

/-- Shifting the canonical sequence agrees exactly with multiplying its real input
by the corresponding base power. -/
theorem wordAt_canonical_shift {B : ℕ} (hB : 0 < B) (R m : ℕ) (x : ℝ) :
    wordAt (canonicalDigits hB x) m R =
      wordAt (canonicalDigits hB ((B : ℝ) ^ m * x)) 0 R := by
  funext j
  apply Fin.ext
  simp only [wordAt, canonicalDigits, zero_add, pow_add]
  congr 1
  ring

namespace Sample

variable {ι : Type*} (S : Sample ι)

/-- Finite digit words and their integer codes have exactly the same entropy. -/
theorem H_wordAt_canonical_eq {B : ℕ} (hB : 0 < B) (R : ℕ) (X : ι → ℝ) :
    S.H (fun i => wordAt (canonicalDigits hB (X i)) 0 R) =
      S.H (fun i => wordCode B R (X i)) := by
  apply le_antisymm
  · exact S.H_le_of_determined _ _ (fun i _ j _ h =>
      (wordAt_canonical_eq_iff hB R (X j) (X i)).mpr h)
  · exact S.H_le_of_determined _ _ (fun i _ j _ h =>
      (wordAt_canonical_eq_iff hB R (X j) (X i)).mp h)

end Sample

@[simp] theorem wordCode_shift_eq_wordAt (B r n : ℕ) (x : ℝ) :
    wordCode B r ((B : ℝ)^n * x) = BinaryObstruction.wordAt B r x n := rfl

@[simp] theorem digit_shift_eq_digitAt (B n : ℕ) (x : ℝ) :
    digit B ((B : ℝ)^n * x) = BinaryObstruction.digitAt B x n := rfl

/-- A finite-alphabet version of the actual natural-valued word code. -/
noncomputable def wordCodeFin {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ) : Fin (B^r) :=
  ⟨wordCode B r x, wordCode_lt hB r x⟩

noncomputable def orbitWord {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ) (n : ℕ) : Fin (B^r) :=
  wordCodeFin hB r ((B : ℝ)^n * x)

@[simp] theorem orbitWord_val {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ) (n : ℕ) :
    (orbitWord hB r x n).val = BinaryObstruction.wordAt B r x n := rfl

end LambertDigits.Digits.Foundation.EntropyTransfer
