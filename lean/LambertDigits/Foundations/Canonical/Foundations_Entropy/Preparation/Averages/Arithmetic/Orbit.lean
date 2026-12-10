import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Definitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Digits

/-!
# The arithmetic series and its shifted orbit

The paper's tail `D_{f,B}(m)` agrees modulo integers with `B^m α_{f,B}`.
The identity is proved for the actual convergent series, including its integer
prefix. Complete additivity then gives the exact dilated-tail reconstruction
used in sub-window tomography.
-/

open Finset

namespace LambertDigits.Averages

/-- The tail `D_{f,B}(m)` in the relevant section, indexed from its first positive offset.
-/
noncomputable def arithmeticTail (B : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, (f (m + j + 1) : ℝ) / (B : ℝ) ^ (j + 1)

/-- The integer prefix of the scaled arithmetic series in the relevant section.
-/
def arithmeticPrefix (B : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ n ∈ range m, f (n + 1) * (B : ℤ) ^ (m - (n + 1))

/-- Cancellation of the fixed power of the base in a shifted series term. -/
theorem scaled_arithmeticTerm {B : ℕ} (hB : B ≠ 0) (f : ℕ → ℤ) (m j : ℕ) :
    (B : ℝ) ^ m * ((f (j + m + 1) : ℝ) / (B : ℝ) ^ (j + m + 1)) =
      (f (m + j + 1) : ℝ) / (B : ℝ) ^ (j + 1) := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast hB
  rw [show j + m + 1 = m + (j + 1) by omega, pow_add]
  simp only [Nat.add_assoc]
  field_simp

/-- Absolute convergence of every shifted arithmetic tail. -/
theorem summable_arithmeticTail_of_summable {B : ℕ} (hB : B ≠ 0) {f : ℕ → ℤ}
    (hf : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (m : ℕ) :
    Summable (fun j : ℕ => (f (m + j + 1) : ℝ) / (B : ℝ) ^ (j + 1)) := by
  have hs := ((summable_nat_add_iff m).mpr hf).mul_left ((B : ℝ) ^ m)
  exact hs.congr (scaled_arithmeticTerm hB f m)

/-- The finite part of `B^m α` is exactly an integer (paper the relevant section).
-/
theorem scaled_arithmeticPrefix {B : ℕ} (hB : B ≠ 0) (f : ℕ → ℤ) (m : ℕ) :
    (B : ℝ) ^ m * (∑ n ∈ range m, (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) =
      (arithmeticPrefix B f m : ℝ) := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast hB
  simp only [arithmeticPrefix, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [pow_sub₀ _ hb (by have := mem_range.mp hn; omega)]
  ring

/-- Exact integer-prefix and tail decomposition of the faithful arithmetic series. -/
theorem pow_mul_additiveSeries_eq_prefix_add_tail {B : ℕ} (hB : B ≠ 0)
    {f : ℕ → ℤ} (hf : Summable (fun n : ℕ =>
      (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (m : ℕ) :
    (B : ℝ) ^ m * additiveSeries B f =
      (arithmeticPrefix B f m : ℝ) + arithmeticTail B f m := by
  have hsum := hf.sum_add_tsum_nat_add m
  rw [additiveSeries, ← hsum, mul_add, scaled_arithmeticPrefix hB, ← tsum_mul_left]
  congr 1
  exact tsum_congr (scaled_arithmeticTerm hB f m)

/-- The paper's tail represents the actual orbit point modulo integers (the relevant section).
-/
theorem fract_pow_mul_additiveSeries_eq {B : ℕ} (hB : B ≠ 0)
    {f : ℕ → ℤ} (hf : Summable (fun n : ℕ =>
      (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (m : ℕ) :
    Int.fract ((B : ℝ) ^ m * additiveSeries B f) = Int.fract (arithmeticTail B f m) := by
  rw [pow_mul_additiveSeries_eq_prefix_add_tail hB hf, Int.fract_intCast_add]

/-- Every finite word of the arithmetic series is the corresponding word of its tail. -/
theorem wordCode_pow_mul_additiveSeries_eq {B : ℕ} (hB : B ≠ 0)
    {f : ℕ → ℤ} (hf : Summable (fun n : ℕ =>
      (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (m R : ℕ) :
    wordCode B R ((B : ℝ) ^ m * additiveSeries B f) =
      wordCode B R (arithmeticTail B f m) := by
  simp only [wordCode, fract_pow_mul_additiveSeries_eq hB hf]

/-- The base-geometric weights form a summable sequence for `B ≥ 2`. -/
theorem summable_one_div_base_pow {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun j : ℕ => 1 / (B : ℝ) ^ (j + 1)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hs := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (B : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hb)
  exact ((summable_nat_add_iff 1).mpr hs).congr fun j => by rw [inv_pow, one_div]

/-- Exact sum of the positive-offset base weights used in the dilation formula. -/
theorem tsum_one_div_base_pow {B : ℕ} (hB : 2 ≤ B) :
    (∑' j : ℕ, 1 / (B : ℝ) ^ (j + 1)) = 1 / ((B : ℝ) - 1) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hb0 : (B : ℝ) ≠ 0 := by linarith
  have hb1 : (B : ℝ) - 1 ≠ 0 := by linarith
  have hr : 1 - (B : ℝ)⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))
  calc (∑' j : ℕ, 1 / (B : ℝ) ^ (j + 1))
      = (B : ℝ)⁻¹ * ∑' j : ℕ, (B : ℝ)⁻¹ ^ j := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        rw [pow_succ, one_div, inv_pow]
        ring
    _ = (B : ℝ)⁻¹ * (1 - (B : ℝ)⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)]
    _ = 1 / ((B : ℝ) - 1) := by field_simp

/-- Complete additivity splits each dilated tail summand into its fixed and varying parts. -/
theorem IsCompletelyAdditive.dilatedTailTerm {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    (B m j : ℕ) {d : ℕ} (hd : 0 < d) :
    (f (d * (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1) =
      (f d : ℝ) * (1 / (B : ℝ) ^ (j + 1)) +
        (f (m + j + 1) : ℝ) / (B : ℝ) ^ (j + 1) := by
  rw [hf hd.ne' (by omega : m + j + 1 ≠ 0), Int.cast_add]
  ring

/-- Exact dilation of the actual arithmetic tail (equation (4.3), the relevant section).
The summability hypothesis follows from the paper's prime bound and complete additivity.
-/
theorem arithmeticTail_dilation {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    arithmeticTail B f m =
      (∑' j : ℕ, (f (d * (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1)) -
        (f d : ℝ) / ((B : ℝ) - 1) := by
  have hfixed := (summable_one_div_base_pow hB).mul_left (f d : ℝ)
  have htail := summable_arithmeticTail_of_summable (by omega : B ≠ 0) hs m
  have heq : (∑' j : ℕ, (f (d * (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1)) =
      (f d : ℝ) / ((B : ℝ) - 1) + arithmeticTail B f m := by
    rw [tsum_congr (fun j => hf.dilatedTailTerm B m j hd), hfixed.tsum_add htail,
      tsum_mul_left, tsum_one_div_base_pow hB, arithmeticTail]
    ring
  rw [heq]
  ring

end LambertDigits.Averages
