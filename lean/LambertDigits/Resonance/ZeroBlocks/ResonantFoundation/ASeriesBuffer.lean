import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Series
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Buffer
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.NormalityBridge

/-!
# The actual A-series after exclusion of the exponent buffer

Every near-tail term is split into an actual natural integer or its literal
small branch. The far tail is the untouched infinite coefficient tail.
The final cylinder and zero-word conclusions are derived from these sums.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

def aSeriesIntegerPart (c t : ℕ) (u e : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ j ∈ Ioc 0 J, if t * j ≤ e j then u j * c ^ (e j - t * j) else 0

def aSeriesSmallSum (c t width : ℕ) (u e h : ℕ → ℕ) (J : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 J, if e j + width + h j < t * j then
    (u j : ℝ) * (c : ℝ) ^ e j / (c : ℝ) ^ (t * j) else 0

def aSeriesFarTail (g : ℕ → ℕ) (B n J : ℕ) : ℝ :=
  ∑' q : ℕ, (g (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)

private theorem sum_Ioc_zero_eq_range_succ {α : Type*} [AddCommMonoid α]
    (v : ℕ → α) (J : ℕ) :
    (∑ j ∈ Ioc 0 J, v j) = ∑ q ∈ range J, v (q + 1) := by
  have hset : Ioc 0 J = Ico 1 (J + 1) := by
    ext x
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  apply sum_congr rfl
  intro q hq
  congr 1
  omega

theorem seriesTail_eq_near_add_far {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / (B : ℝ) ^ m)) (n J : ℕ) :
    seriesTail g B n = (∑ j ∈ Ioc 0 J, (g (n + j) : ℝ) / (B : ℝ) ^ j) +
      aSeriesFarTail g B n J := by
  have hh := (summable_seriesTail_terms hB hs n).sum_add_tsum_nat_add J
  rw [sum_Ioc_zero_eq_range_succ]
  simpa only [seriesTail, aSeriesFarTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using hh.symm

theorem aSeriesFarTail_nonneg (g : ℕ → ℕ) (B n J : ℕ) : 0 ≤ aSeriesFarTail g B n J := by
  apply tsum_nonneg
  intro q
  positivity

theorem aSeriesFarTail_eq_scaled_tail (g : ℕ → ℕ) (B n J : ℕ) :
    aSeriesFarTail g B n J = (1 / (B : ℝ) ^ J) * seriesTail g B (n + J) := by
  unfold aSeriesFarTail seriesTail
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  rw [show J + q + 1 = J + (q + 1) by omega, pow_add]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

theorem buffer_term_eq_integer_add_small {c : ℕ} (hc : 0 < c)
    (t width u e h j : ℕ)
    (hno : u = 0 ∨ ¬(e + 1 ≤ t * j ∧ t * j ≤ e + width + h)) :
    (u : ℝ) * (c : ℝ) ^ e / (c : ℝ) ^ (t * j) =
      ((if t * j ≤ e then u * c ^ (e - t * j) else 0 : ℕ) : ℝ) +
        (if e + width + h < t * j then
          (u : ℝ) * (c : ℝ) ^ e / (c : ℝ) ^ (t * j) else 0) := by
  rcases hno with hu | hno
  · subst u
    split_ifs <;> simp
  · rcases no_hit_dichotomy hno with hlarge | hsmall
    · have hnot : ¬e + width + h < t * j := by omega
      rw [if_pos hlarge, if_neg hnot, add_zero, Nat.cast_mul, Nat.cast_pow]
      have hpow : (c : ℝ) ^ e = (c : ℝ) ^ (e - t * j) * (c : ℝ) ^ (t * j) := by
        rw [← pow_add, Nat.sub_add_cancel hlarge]
      rw [hpow]
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    · have hnot : ¬t * j ≤ e := by omega
      simp only [if_neg hnot, Nat.cast_zero, if_pos hsmall, zero_add]

theorem near_tail_eq_integer_add_small {c t n J width : ℕ} (hc : 0 < c)
    (g u e h : ℕ → ℕ)
    (hcoeff : ∀ j ∈ Ioc 0 J, g (n + j) = u j * c ^ e j)
    (hno : ∀ j ∈ Ioc 0 J, u j = 0 ∨
      ¬(e j + 1 ≤ t * j ∧ t * j ≤ e j + width + h j)) :
    (∑ j ∈ Ioc 0 J, (g (n + j) : ℝ) / ((c ^ t : ℕ) : ℝ) ^ j) =
      (aSeriesIntegerPart c t u e J : ℝ) + aSeriesSmallSum c t width u e h J := by
  simp only [aSeriesIntegerPart, aSeriesSmallSum, Nat.cast_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [hcoeff j hj, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  exact buffer_term_eq_integer_add_small hc t width (u j) (e j) (h j) j (hno j hj)

theorem aSeriesSmallSum_nonneg (c t width : ℕ) (u e h : ℕ → ℕ) (J : ℕ) :
    0 ≤ aSeriesSmallSum c t width u e h J := by
  apply sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem aSeriesSmallSum_le (c t width : ℕ) (hc : 2 ≤ c) (u e h : ℕ → ℕ) (J : ℕ)
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j) :
    aSeriesSmallSum c t width u e h J ≤ (J : ℝ) / (c : ℝ) ^ width := by
  calc
    _ ≤ ∑ _j ∈ Ioc 0 J, (1 / (c : ℝ) ^ width) := by
      apply sum_le_sum
      intro j hj
      split_ifs with hgap
      · exact (small_term_of_exponent_gap (by exact_mod_cast (by omega : 1 < c))
          (by exact_mod_cast hu j hj) hgap).le
      · positivity
    _ = _ := by simp [div_eq_mul_inv]

private theorem pow_base_ge_two {c t : ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t) : 2 ≤ c ^ t := by
  calc
    2 ≤ c := hc
    _ = c ^ 1 := by rw [pow_one]
    _ ≤ c ^ t := Nat.pow_le_pow_right (by omega : 0 < c) ht

theorem fract_scaled_series_eq_small_far {c t n J width : ℕ}
    (hc : 2 ≤ c) (ht : 1 ≤ t) (g u e h : ℕ → ℕ)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hcoeff : ∀ j ∈ Ioc 0 J, g (n + j) = u j * c ^ e j)
    (hno : ∀ j ∈ Ioc 0 J, u j = 0 ∨
      ¬(e j + 1 ≤ t * j ∧ t * j ≤ e j + width + h j)) :
    Int.fract (((c ^ t : ℕ) : ℝ) ^ n * seriesValue g (c ^ t)) =
      Int.fract (aSeriesSmallSum c t width u e h J + aSeriesFarTail g (c ^ t) n J) := by
  have hB := pow_base_ge_two hc ht
  rw [fract_scaled_seriesValue_eq_fract_tail hB hs n,
    seriesTail_eq_near_add_far hB hs n J,
    near_tail_eq_integer_add_small (by omega : 0 < c) g u e h hcoeff hno,
    add_assoc, Int.fract_natCast_add]

theorem fraction_lt_of_buffer_small_far {c t n J width L : ℕ}
    (hc : 2 ≤ c) (ht : 1 ≤ t) (g u e h : ℕ → ℕ)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hcoeff : ∀ j ∈ Ioc 0 J, g (n + j) = u j * c ^ e j)
    (hno : ∀ j ∈ Ioc 0 J, u j = 0 ∨
      ¬(e j + 1 ≤ t * j ∧ t * j ≤ e j + width + h j))
    (hsmall : aSeriesSmallSum c t width u e h J + aSeriesFarTail g (c ^ t) n J <
      1 / ((c ^ t : ℕ) : ℝ) ^ L) :
    Int.fract (((c ^ t : ℕ) : ℝ) ^ n * seriesValue g (c ^ t)) <
      1 / ((c ^ t : ℕ) : ℝ) ^ L := by
  rw [fract_scaled_series_eq_small_far hc ht g u e h hs hcoeff hno]
  have hz := add_nonneg (aSeriesSmallSum_nonneg c t width u e h J)
    (aSeriesFarTail_nonneg g (c ^ t) n J)
  have hfloor : (0 : ℤ) ≤ ⌊aSeriesSmallSum c t width u e h J +
      aSeriesFarTail g (c ^ t) n J⌋ := Int.floor_nonneg.mpr hz
  have hfloorR : (0 : ℝ) ≤ (⌊aSeriesSmallSum c t width u e h J +
      aSeriesFarTail g (c ^ t) n J⌋ : ℤ) := by exact_mod_cast hfloor
  unfold Int.fract
  linarith

theorem zero_word_of_buffer_small_far {c t n J width L : ℕ}
    (hc : 2 ≤ c) (ht : 1 ≤ t) (g u e h : ℕ → ℕ)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hcoeff : ∀ j ∈ Ioc 0 J, g (n + j) = u j * c ^ e j)
    (hno : ∀ j ∈ Ioc 0 J, u j = 0 ∨
      ¬(e j + 1 ≤ t * j ∧ t * j ≤ e j + width + h j))
    (hsmall : aSeriesSmallSum c t width u e h J + aSeriesFarTail g (c ^ t) n J <
      1 / ((c ^ t : ℕ) : ℝ) ^ L) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0 := by
  apply (wordAt_zero_iff (by have := pow_base_ge_two hc ht; omega) L _ n).mpr
  exact fraction_lt_of_buffer_small_far hc ht g u e h hs hcoeff hno hsmall

end
end LambertDigits.Digits.Foundation.Resonant
