import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.IntegerCarry
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ProfileFarTail
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.NormalityBridge
import LambertDigits.Digits.Foundation.BinaryObstruction.Series

/-!
# The original positive-index series and the harmless index-zero integer

The research series convention includes `g 0`. This file identifies it with
the literal sum over positive naturals plus that integer. Every scaled
fractional part, digit word, normality assertion and carry-free fractional
part is transferred by proved equalities. For the divisor profile the
positive-index series is exactly the Erdős–Borwein Lambert series.
-/

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

def positiveSeriesValue (g : ℕ → ℕ) (B : ℕ) : ℝ :=
  ∑' n : ℕ+, (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)

theorem summable_positiveSeries_terms {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) :
    Summable (fun n : ℕ+ => (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) :=
  hs.comp_injective PNat.coe_injective

theorem seriesValue_eq_zero_add_positive {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) :
    seriesValue g B = (g 0 : ℝ) + positiveSeriesValue g B := by
  simpa only [seriesValue, positiveSeriesValue, pow_zero, div_one] using
    (tsum_zero_pnat_eq_tsum_nat hs).symm

theorem positiveSeriesValue_eq_seriesValue_sub_zero {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) :
    positiveSeriesValue g B = seriesValue g B - (g 0 : ℝ) := by
  rw [seriesValue_eq_zero_add_positive hs]
  ring

theorem scaled_seriesValue_eq_integer_add_positive {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    (B : ℝ) ^ N * seriesValue g B =
      ((B ^ N * g 0 : ℕ) : ℝ) + (B : ℝ) ^ N * positiveSeriesValue g B := by
  rw [seriesValue_eq_zero_add_positive hs, mul_add, Nat.cast_mul, Nat.cast_pow]

theorem fract_scaled_positiveSeries_eq_seriesValue {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    Int.fract ((B : ℝ) ^ N * positiveSeriesValue g B) =
      Int.fract ((B : ℝ) ^ N * seriesValue g B) := by
  rw [scaled_seriesValue_eq_integer_add_positive hs, Int.fract_natCast_add]

theorem fract_scaled_positiveSeries_eq_tail {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    Int.fract ((B : ℝ) ^ N * positiveSeriesValue g B) = Int.fract (seriesTail g B N) := by
  rw [fract_scaled_positiveSeries_eq_seriesValue hs,
    fract_scaled_seriesValue_eq_fract_tail hB hs]

theorem wordAt_positiveSeries_eq_seriesValue {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (L N : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L (positiveSeriesValue g B) N =
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L (seriesValue g B) N := by
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.wordAt
  rw [fract_scaled_positiveSeries_eq_seriesValue hs]

theorem isNormal_positiveSeries_iff_seriesValue {g : ℕ → ℕ} {B : ℕ}
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (positiveSeriesValue g B) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue g B) := by
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal
  simp only [wordAt_positiveSeries_eq_seriesValue hs]

theorem fract_scaled_positive_powerSeries_eq_carryFreeTail (f : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (2 : ℝ) ^ f n / (4 : ℝ) ^ n)) (N : ℕ) :
    Int.fract ((4 : ℝ) ^ N * positiveSeriesValue (fun n => 2 ^ f n) 4) =
      Int.fract (carryFreeTail f N) := by
  have hs' : Summable (fun n : ℕ => ((2 ^ f n : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
  have hh := fract_scaled_positiveSeries_eq_seriesValue (B := 4) hs' N
  norm_num only [Nat.cast_ofNat] at hh
  rw [hh]
  exact fract_scaled_powerSeries_eq_carryFreeTail f hs N

theorem profileProduct_zero (G : ℕ → ℕ) : profileProduct G 0 = 1 := by
  simp [profileProduct]

theorem profile_seriesValue_eq_one_add_positive (G : ℕ → ℕ) {B : ℕ}
    (hs : Summable (fun n : ℕ => (profileProduct G n : ℝ) / (B : ℝ) ^ n)) :
    seriesValue (profileProduct G) B = 1 + positiveSeriesValue (profileProduct G) B := by
  rw [seriesValue_eq_zero_add_positive hs, profileProduct_zero, Nat.cast_one]

theorem positive_divisor_profile_eq_erdosBorwein {B : ℕ} (hB : 2 ≤ B) :
    positiveSeriesValue (profileProduct (fun v => v + 1)) B =
      LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := by
  calc
    _ = ∑' n : ℕ+, (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ) := by
      apply tsum_congr
      intro n
      rw [profileProduct_divisor (by exact n.pos.ne')]
    _ = LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue B :=
      tsum_pnat_eq_tsum_of_eq_zero
        (f := fun n : ℕ => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / (B : ℝ) ^ n)
        (by simp [LambertDigits.Digits.Foundation.BinaryObstruction.tau])
    _ = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein hB

theorem summable_divisor_profile_terms {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (profileProduct (fun v => v + 1) n : ℝ) / (B : ℝ) ^ n) := by
  have hh : Summable (fun n : ℕ+ =>
      (profileProduct (fun v => v + 1) (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
    apply ((LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms hB).comp_injective PNat.coe_injective).congr
    intro n
    simp only [Function.comp_apply]
    rw [profileProduct_divisor (by exact n.pos.ne')]
  exact summable_pnat_iff_summable_nat.mp hh

theorem divisor_profile_seriesValue_eq_one_add_erdosBorwein {B : ℕ} (hB : 2 ≤ B) :
    seriesValue (profileProduct (fun v => v + 1)) B =
      1 + LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := by
  rw [profile_seriesValue_eq_one_add_positive _ (summable_divisor_profile_terms hB),
    positive_divisor_profile_eq_erdosBorwein hB]

theorem fract_scaled_erdosBorwein_eq_divisor_profile {B : ℕ} (hB : 2 ≤ B) (N : ℕ) :
    Int.fract ((B : ℝ) ^ N * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) =
      Int.fract ((B : ℝ) ^ N * seriesValue (profileProduct (fun v => v + 1)) B) := by
  rw [← positive_divisor_profile_eq_erdosBorwein hB]
  exact fract_scaled_positiveSeries_eq_seriesValue (summable_divisor_profile_terms hB) N

end
end LambertDigits.Digits.Foundation.Resonant
