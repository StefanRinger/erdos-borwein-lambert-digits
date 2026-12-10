import LambertDigits.Binary.CircleOrbit

/-! # Integer left columns disappear from every Fourier test

The natural-exponent integer-carry bound already exists in LambertDigits.Binary.CircleOrbit.
This small adapter handles the actual signed proxy height difference and
removes any finite family of these integer jumps without altering a phase.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

/-- The same integer-carry cutoff for an integer-valued column exponent. -/
theorem circleOrbitNorm_int_zero {B b : ℕ} {w : ℝ} {e : ℤ}
    (hden : ∃ z : ℤ, (B : ℝ) ^ b * w = z) (he : (b : ℤ) ≤ e) :
    circleOrbitNorm B w e = 0 := by
  have he0 : 0 ≤ e := le_trans (Int.natCast_nonneg b) he
  have hb : b ≤ e.toNat := by
    exact_mod_cast (show (b : ℤ) ≤ (e.toNat : ℤ) by simpa only [Int.toNat_of_nonneg he0] using he)
  simpa only [Int.toNat_of_nonneg he0] using circleOrbitNorm_nat_zero hden hb

/-- Every integer-frequency Fourier test is identically one on a left column. -/
theorem phaseChar_left_column_eq_one {B b : ℕ} {w : ℝ} {e : ℤ}
    (hden : ∃ z : ℤ, (B : ℝ) ^ b * w = z) (he : (b : ℤ) ≤ e) (h : ℤ) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ e * w)) = 1 := by
  have hz := circleOrbitNorm_int_zero hden he
  have hh := norm_phaseChar_int_mul_sub_one_le_circle h ((B : ℝ) ^ e * w)
  change ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ e * w)) - 1‖ ≤
    (2 * Real.pi * |(h : ℝ)|) * circleOrbitNorm B w e at hh
  rw [hz, mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

/-- Delete the exact integral left prefix from a finite real source sum. -/
theorem phaseChar_prefix_delete_left {B b : ℕ} (s : Finset ℕ)
    (height : ℕ → ℤ) (weight : ℕ → ℝ)
    (hden : ∀ n ∈ s, ∃ z : ℤ, (B : ℝ) ^ b * weight n = z)
    (m : ℕ) (h : ℤ) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
      ∑ n ∈ s, (B : ℝ) ^ ((m : ℤ) - height n) * weight n) =
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
      ∑ n ∈ s.filter (fun n => (m : ℤ) - b < height n),
        (B : ℝ) ^ ((m : ℤ) - height n) * weight n) := by
  rw [mul_sum, mul_sum, LambertDigits.Digits.Laws.phaseChar_sum, LambertDigits.Digits.Laws.phaseChar_sum, prod_filter]
  apply prod_congr rfl
  intro n hn
  by_cases hkeep : (m : ℤ) - b < height n
  · rw [if_pos hkeep]
  · rw [if_neg hkeep]
    exact phaseChar_left_column_eq_one (hden n hn) (by omega) h

#print axioms circleOrbitNorm_int_zero
#print axioms phaseChar_left_column_eq_one
#print axioms phaseChar_prefix_delete_left

end LambertDigits.Binary
