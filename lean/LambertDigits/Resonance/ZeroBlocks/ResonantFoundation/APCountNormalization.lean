import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage

/-!
# Exact normalization of raw AP counts

The classical count may use X=N/Q, whereas the actual probability uses the
integer class size. Both its relative-error correction and its absolute
remainder multiplier are proved explicitly below.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem apClass_inv_card_le {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N) (a : ℕ) :
    1 / ((apClass N Q a).card : ℝ) ≤ 2 * (Q : ℝ) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNQ : (2 : ℝ) ≤ (N : ℝ) / Q := (le_div_iff₀ hQr).mpr (by exact_mod_cast hN)
  have he := (abs_lt.mp (apClass_card_error (N := N) (a := a) hQ)).1
  have hlower : ((N : ℝ) / Q) / 2 ≤ (apClass N Q a).card := by linarith
  calc
    _ ≤ 1 / (((N : ℝ) / Q) / 2) :=
      one_div_le_one_div_of_le (by positivity) hlower
    _ = _ := by field_simp

theorem count_normalization_ratio {X Y b : ℝ} (hY : 0 < Y)
    (hXY : |X - Y| ≤ 1) (hb : 1 / Y ≤ b) : X / Y ≤ 1 + b := by
  have hupper : X ≤ Y + 1 := by have h := (abs_le.mp hXY).2; linarith
  calc
    X / Y ≤ (Y + 1) / Y := div_le_div_of_nonneg_right hupper hY.le
    _ = 1 + 1 / Y := by field_simp
    _ ≤ 1 + b := add_le_add le_rfl hb

theorem normalize_pattern_count {X Y C m ε A b : ℝ} (hY : 0 < Y)
    (hXY : |X - Y| ≤ 1) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hb : 1 / Y ≤ b) (hcount : |C - X * m| ≤ X * ε * m + A) :
    |C / Y - m| ≤ (ε + (ε + 1) * b) * m + b * A := by
  have hratio := count_normalization_ratio hY hXY hb
  have hsplit : C / Y - m = (C - X * m) / Y + (X - Y) * m / Y := by
    field_simp
    ring
  calc
    |C / Y - m| = |(C - X * m) / Y + (X - Y) * m / Y| := by rw [hsplit]
    _ ≤ |(C - X * m) / Y| + |(X - Y) * m / Y| := abs_add_le _ _
    _ = |C - X * m| / Y + |X - Y| * m / Y := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hY, abs_of_nonneg hm]
    _ ≤ (X * ε * m + A) / Y + m / Y := by
      apply add_le_add (div_le_div_of_nonneg_right hcount hY.le)
      apply div_le_div_of_nonneg_right _ hY.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hXY hm
    _ = (X / Y) * (ε * m) + (1 / Y) * A + (1 / Y) * m := by ring
    _ ≤ (1 + b) * (ε * m) + b * A + b * m := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hratio (mul_nonneg hε hm))
        (mul_le_mul_of_nonneg_right hb hA)) (mul_le_mul_of_nonneg_right hb hm)
    _ = _ := by ring

theorem normalize_extra_count {X Y C m ε A b : ℝ} (hY : 0 < Y)
    (hXY : |X - Y| ≤ 1) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hb : 1 / Y ≤ b) (hcount : C ≤ X * (1 + ε) * m + A) :
    C / Y ≤ (1 + (ε + (ε + 1) * b)) * m + b * A := by
  have hratio := count_normalization_ratio hY hXY hb
  calc
    C / Y ≤ (X * (1 + ε) * m + A) / Y := div_le_div_of_nonneg_right hcount hY.le
    _ = (X / Y) * ((1 + ε) * m) + (1 / Y) * A := by ring
    _ ≤ (1 + b) * ((1 + ε) * m) + b * A := by
      exact add_le_add (mul_le_mul_of_nonneg_right hratio (by positivity))
        (mul_le_mul_of_nonneg_right hb hA)
    _ = _ := by ring

end LambertDigits.Digits.Foundation.Resonant
