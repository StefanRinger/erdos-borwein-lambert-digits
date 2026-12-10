import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.PrimeGapNormality.BFree.Definitions
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Base-`B` digits, word codes and the circle distance

Paper the paper, the relevant section: the canonical digit sequence of a real `x` is
`z_k(x) = ⌊B {B^{k-1} x}⌋`, and for `m ≥ 0`, `ℓ ≥ 1` the integer code
`⌊B^ℓ {B^m x}⌋ = ∑_{j=1}^{ℓ} z_{m+j}(x) B^{ℓ-j}` encodes the word `(z_{m+1},…,z_{m+ℓ})`.

* `wordCode B ℓ y = ⌊B^ℓ · fract y⌋`; for `y = B^m x` this is the paper's code of the
  `ℓ`-word at position `m`.
* `digit B y = ⌊B · fract y⌋` is the first digit of `y`.
* `circDist x y = |x - y - round (x - y)|` is the circle metric `d_𝕋` of the relevant section.

The link to the cylinder sets of `PrimeGapNormality.BFree.IsNormal` is
`fract_mem_digitCylinder_iff`.
-/

open Finset

namespace LambertDigits.Averages

/-- First base-`B` digit of `y`: `⌊B · fract y⌋`. -/
noncomputable def digit (B : ℕ) (y : ℝ) : ℕ := ⌊(B : ℝ) * Int.fract y⌋₊

/-- Integer code `⌊B^R · fract y⌋ ∈ {0, …, B^R - 1}` of the length-`R` word read from `y`.
For `y = B^m x` it is the paper's `code_{B^R}(T_B^m x)`. -/
noncomputable def wordCode (B R : ℕ) (y : ℝ) : ℕ := ⌊(B : ℝ) ^ R * Int.fract y⌋₊

/-- Circle distance `d_𝕋(x, y) = min_{k ∈ ℤ} |x - y - k|`. -/
noncomputable def circDist (x y : ℝ) : ℝ := |x - y - round (x - y)|

/-! ### Circle distance -/

/-- The circle distance is nonnegative (paper the relevant section).
-/
theorem circDist_nonneg (x y : ℝ) : 0 ≤ circDist x y := abs_nonneg _

/-- The circle distance is at most one half (paper the relevant section).
-/
theorem circDist_le_half (x y : ℝ) : circDist x y ≤ 1 / 2 := abs_sub_round (x - y)

/-- `d_𝕋(x,y) ≤ |x - y - k|` for every integer `k`. -/
theorem circDist_le_abs_sub_int (x y : ℝ) (k : ℤ) : circDist x y ≤ |x - y - k| :=
  round_le (x - y) k

/-! ### Digits and word codes -/

/-- Integer translations preserve the first digit (paper the relevant section).
-/
@[simp]
theorem digit_add_intCast (B : ℕ) (y : ℝ) (k : ℤ) : digit B (y + k) = digit B y := by
  simp [digit]

/-- Integer translations preserve finite word codes (paper the relevant section).
-/
@[simp]
theorem wordCode_add_intCast (B R : ℕ) (y : ℝ) (k : ℤ) :
    wordCode B R (y + k) = wordCode B R y := by
  simp [wordCode]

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

/-- The paper's word code is the cylinder index used by `PrimeGapNormality.BFree.IsNormal`. -/
theorem fract_mem_digitCylinder_iff {B : ℕ} (hB : 0 < B) (R v : ℕ) (y : ℝ) :
    Int.fract y ∈ PrimeGapNormality.BFree.digitCylinder B R v ↔ wordCode B R y = v := by
  have hF : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast hB) R
  unfold PrimeGapNormality.BFree.digitCylinder wordCode
  rw [Set.mem_Ico, Nat.floor_eq_iff (mul_nonneg hF.le (Int.fract_nonneg y)),
    div_le_iff₀ hF, lt_div_iff₀ hF]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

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

/-- The first digit is `⌊B y⌋ mod B`. -/
theorem digit_intCast_eq_emod {B : ℕ} (hB : 0 < B) (y : ℝ) :
    (digit B y : ℤ) = ⌊(B : ℝ) * y⌋ % (B : ℤ) := by
  have hnn : 0 ≤ (B : ℝ) * Int.fract y := mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg y)
  have h1 : (digit B y : ℤ) = ⌊(B : ℝ) * y⌋ - (B : ℤ) * ⌊y⌋ := by
    unfold digit
    rw [Int.natCast_floor_eq_floor hnn]
    have : (B : ℝ) * Int.fract y = (B : ℝ) * y - (((B : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by
      unfold Int.fract
      push_cast
      ring
    rw [this, Int.floor_sub_intCast]
  have hlt : (digit B y : ℤ) < B := by exact_mod_cast digit_lt hB y
  have hge : (0 : ℤ) ≤ digit B y := Int.natCast_nonneg _
  calc (digit B y : ℤ) = (digit B y : ℤ) % B := (Int.emod_eq_of_lt hge hlt).symm
    _ = (⌊(B : ℝ) * y⌋ - (B : ℤ) * ⌊y⌋) % B := by rw [h1]
    _ = ⌊(B : ℝ) * y⌋ % B := by
      rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]

/-- Equal scaled integer floors give equal first digits (paper the relevant section).
-/
theorem digit_eq_of_floor_eq {B : ℕ} (hB : 0 < B) {x y : ℝ}
    (h : ⌊(B : ℝ) * x⌋ = ⌊(B : ℝ) * y⌋) : digit B x = digit B y := by
  have h' : (digit B x : ℤ) = digit B y := by
    rw [digit_intCast_eq_emod hB, digit_intCast_eq_emod hB, h]
  exact_mod_cast h'

/-- A digit change between `y` and `y + e` (`e ≥ 0`) forces a jump of `⌊B ·⌋`. -/
theorem floor_lt_of_digit_ne {B : ℕ} (hB : 0 < B) {y e : ℝ} (he : 0 ≤ e)
    (h : digit B y ≠ digit B (y + e)) : ⌊(B : ℝ) * y⌋ < ⌊(B : ℝ) * (y + e)⌋ := by
  have hmono : ⌊(B : ℝ) * y⌋ ≤ ⌊(B : ℝ) * (y + e)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B))
  rcases hmono.lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (digit_eq_of_floor_eq hB heq) h

end LambertDigits.Averages
