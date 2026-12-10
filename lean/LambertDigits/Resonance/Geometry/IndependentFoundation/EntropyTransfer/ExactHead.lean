import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.GridWordFibres
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.BigOperators.Intervals

/-! # Exact short-head division and an arbitrary real remainder

The coefficient sequence is integer-valued and may be signed. Only selected
short-head positions are required to be exactly divisible by `^j`; all
other positions are kept in an unrestricted real shift. Reducing the head
modulo `^L` changes the resulting real phase by an integer.
-/

namespace LambertDigits.Digits.Foundation.Pivot

open Finset

/-- The integral numerator of the selected exact head. -/
def exactHead (B0 B1 L : ℕ) (E : Finset ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ j ∈ E, (x j / (B0 : ℤ) ^ j) * (B1 : ℤ) ^ (L - j)

/-- The unselected finite terms, with no divisibility or size condition. -/
noncomputable def remainderShift (B0 B1 L' : ℕ) (E : Finset ℕ) (x : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Ioc 0 L' \ E, (x j : ℝ) / ((B0 : ℝ) * B1) ^ j

/-- Exact division at one selected position. -/
theorem exact_head_term {B0 B1 L j : ℕ} (hB0 : 0 < B0) (hB1 : 0 < B1)
    (hj : j ≤ L) (x : ℤ) (hdiv : (B0 : ℤ) ^ j ∣ x) :
    (x : ℝ) / ((B0 : ℝ) * B1) ^ j =
      (((x / (B0 : ℤ) ^ j) * (B1 : ℤ) ^ (L - j) : ℤ) : ℝ) / (B1 : ℝ) ^ L := by
  have h0 : (B0 : ℝ) ≠ 0 := by exact_mod_cast hB0.ne'
  have h1 : (B1 : ℝ) ≠ 0 := by exact_mod_cast hB1.ne'
  have hcast : ((x / (B0 : ℤ) ^ j : ℤ) : ℝ) = (x : ℝ) / (B0 : ℝ) ^ j := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      Int.cast_div (α := ℝ) hdiv (by simpa only [Int.cast_pow, Int.cast_natCast] using pow_ne_zero j h0)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hcast]
  have hp : (B1 : ℝ) ^ L = (B1 : ℝ) ^ j * (B1 : ℝ) ^ (L - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hp, mul_pow]
  field_simp

/-- The selected short head equals its integer numerator divided by `^L`.
-/
theorem exact_head_sum {B0 B1 L : ℕ} (hB0 : 0 < B0) (hB1 : 0 < B1)
    (E : Finset ℕ) (x : ℕ → ℤ) (hE : ∀ j ∈ E, j ≤ L)
    (hdiv : ∀ j ∈ E, (B0 : ℤ) ^ j ∣ x j) :
    (∑ j ∈ E, (x j : ℝ) / ((B0 : ℝ) * B1) ^ j) =
      (exactHead B0 B1 L E x : ℝ) / (B1 : ℝ) ^ L := by
  simp only [exactHead, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  simpa only [div_eq_mul_inv] using exact_head_term hB0 hB1 (hE j hj) (x j) (hdiv j hj)

/-- The full finite code splits into the exact short head and the arbitrary
real shift made from every remaining position. -/
theorem finite_code_eq_exact_head_add_shift {B0 B1 L L' : ℕ}
    (hB0 : 0 < B0) (hB1 : 0 < B1) (hLL' : L ≤ L')
    (E : Finset ℕ) (x : ℕ → ℤ) (hE : E ⊆ Ioc 0 L)
    (hdiv : ∀ j ∈ E, (B0 : ℤ) ^ j ∣ x j) :
    (∑ j ∈ Ioc 0 L', (x j : ℝ) / ((B0 : ℝ) * B1) ^ j) =
      (exactHead B0 B1 L E x : ℝ) / (B1 : ℝ) ^ L + remainderShift B0 B1 L' E x := by
  have hE' : E ⊆ Ioc 0 L' := by
    intro j hj
    have h := mem_Ioc.mp (hE hj)
    exact mem_Ioc.mpr ⟨h.1, h.2.trans hLL'⟩
  have hsum := Finset.sum_sdiff hE' (f := fun j => (x j : ℝ) / ((B0 : ℝ) * B1) ^ j)
  rw [exact_head_sum hB0 hB1 E x (fun j hj => (mem_Ioc.mp (hE hj)).2) hdiv] at hsum
  simpa only [remainderShift, add_comm] using hsum.symm

/-- The same exact identity with any remote real tail appended. -/
theorem code_with_tail_eq_exact_head {B0 B1 L L' : ℕ}
    (hB0 : 0 < B0) (hB1 : 0 < B1) (hLL' : L ≤ L')
    (E : Finset ℕ) (x : ℕ → ℤ) (hE : E ⊆ Ioc 0 L)
    (hdiv : ∀ j ∈ E, (B0 : ℤ) ^ j ∣ x j) (tail : ℝ) :
    (∑ j ∈ Ioc 0 L', (x j : ℝ) / ((B0 : ℝ) * B1) ^ j) + tail =
      (exactHead B0 B1 L E x : ℝ) / (B1 : ℝ) ^ L +
        remainderShift B0 B1 L' E x + tail := by
  rw [finite_code_eq_exact_head_add_shift hB0 hB1 hLL' E x hE hdiv]

/-- Replacing an integer numerator by its canonical remainder changes the
phase by an integer, for every real shift (positive or negative). -/
theorem fract_head_mod {Q : ℕ} (hQ : 0 < Q) (Y : ℤ) (sigma : ℝ) :
    Int.fract ((Y : ℝ) / Q + sigma) =
      Int.fract (((Y % (Q : ℤ) : ℤ) : ℝ) / Q + sigma) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hy : (Y : ℝ) = ((Y % (Q : ℤ) : ℤ) : ℝ) + (Q : ℝ) * ((Y / (Q : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv Y (Q : ℤ)).symm
  have heq : (Y : ℝ) / Q + sigma =
      (((Y % (Q : ℤ) : ℤ) : ℝ) / Q + sigma) + ((Y / (Q : ℤ) : ℤ) : ℝ) := by
    rw [hy]
    field_simp
    ring
  rw [heq, Int.fract_add_intCast]

theorem circleCode_head_mod {Q : ℕ} (hQ : 0 < Q) (M : ℕ) (Y : ℤ) (sigma : ℝ) :
    circleCode M ((Y : ℝ) / Q + sigma) =
      circleCode M (((Y % (Q : ℤ) : ℤ) : ℝ) / Q + sigma) := by
  unfold circleCode
  rw [fract_head_mod hQ]

/-- The true selected-head code is exactly the code of its finite ``-adic
residue plus the untouched real shift.
-/
theorem wordCode_exact_head_mod {B1 : ℕ} (hB1 : 0 < B1)
    (B ell L : ℕ) (Y : ℤ) (sigma : ℝ) :
    wordCode B ell ((Y : ℝ) / (B1 : ℝ) ^ L + sigma) =
      wordCode B ell (((Y % ((B1 : ℤ) ^ L) : ℤ) : ℝ) / (B1 : ℝ) ^ L + sigma) := by
  simpa only [wordCode, Nat.cast_pow, Int.natCast_pow] using
    circleCode_head_mod (pow_pos hB1 L) (B ^ ell) Y sigma

/-- A signed integer head represented in the actual finite grid. -/
def canonicalHeadResidue (Q : ℕ) (hQ : 0 < Q) (Y : ℤ) : Fin Q :=
  ⟨(Y % (Q : ℤ)).toNat, (Int.toNat_lt_of_ne_zero hQ.ne').2
    (Int.emod_lt_of_pos Y (by exact_mod_cast hQ))⟩

theorem canonicalHeadResidue_cast (Q : ℕ) (hQ : 0 < Q) (Y : ℤ) :
    (canonicalHeadResidue Q hQ Y : ℝ) = ((Y % (Q : ℤ) : ℤ) : ℝ) := by
  change (((Y % (Q : ℤ)).toNat : ℕ) : ℝ) = _
  exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg Y (by exact_mod_cast hQ.ne'))

theorem circleCode_headResidue {Q : ℕ} (hQ : 0 < Q) (M : ℕ) (Y : ℤ) (sigma : ℝ) :
    circleCode M ((Y : ℝ) / Q + sigma) =
      circleCode M ((canonicalHeadResidue Q hQ Y : ℝ) / Q + sigma) := by
  rw [canonicalHeadResidue_cast]
  exact circleCode_head_mod hQ M Y sigma

/-- Altering only selected head terms leaves the real remainder exactly fixed. -/
theorem remainderShift_eq_of_eq_off_head (B0 B1 L' : ℕ) (E : Finset ℕ)
    (x y : ℕ → ℤ) (hxy : ∀ j ∈ Ioc 0 L' \ E, x j = y j) :
    remainderShift B0 B1 L' E x = remainderShift B0 B1 L' E y := by
  unfold remainderShift
  exact sum_congr rfl fun j hj => by rw [hxy j hj]

/-- The actual finite base-`*` word is the translated grid code of the
selected exact head, with every unselected term retained in the shift.
-/
theorem finite_wordCode_eq_headResidue {B0 B1 L L' : ℕ}
    (hB0 : 0 < B0) (hB1 : 0 < B1) (hLL' : L ≤ L')
    (E : Finset ℕ) (x : ℕ → ℤ) (hE : E ⊆ Ioc 0 L)
    (hdiv : ∀ j ∈ E, (B0 : ℤ) ^ j ∣ x j) (ell : ℕ) :
    wordCode (B0 * B1) ell
        (∑ j ∈ Ioc 0 L', (x j : ℝ) / ((B0 : ℝ) * B1) ^ j) =
      circleCode ((B0 * B1) ^ ell)
        ((canonicalHeadResidue (B1 ^ L) (pow_pos hB1 L) (exactHead B0 B1 L E x) : ℝ) /
          (B1 : ℝ) ^ L + remainderShift B0 B1 L' E x) := by
  rw [finite_code_eq_exact_head_add_shift hB0 hB1 hLL' E x hE hdiv]
  simpa only [wordCode, Nat.cast_pow] using
    circleCode_headResidue (pow_pos hB1 L) ((B0 * B1) ^ ell)
      (exactHead B0 B1 L E x) (remainderShift B0 B1 L' E x)

end LambertDigits.Digits.Foundation.Pivot
