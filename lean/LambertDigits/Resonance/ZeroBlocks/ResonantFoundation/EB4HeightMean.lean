import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMean

/-!
# The actual EB(4) small-factor height has residue mean at most 3/2

This is the literal noncanonical divisor profile G(v)=v+1.  Its prime-wise
majorant is 2 at valuation two, and gains one at each later even valuation.
Thus the numerical H=3/2 used in the L=512 certificate is preserved.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem succ_le_two_pow_half (v : ℕ) : v + 1 ≤ 2 ^ (1 + v / 2) := by
  have hp : v / 2 + 1 ≤ 2 ^ (v / 2) := Nat.succ_le_of_lt (v / 2).lt_two_pow_self
  calc
    v + 1 ≤ 2 * (v / 2 + 1) := by omega
    _ ≤ 2 * 2 ^ (v / 2) := Nat.mul_le_mul_left 2 hp
    _ = _ := by rw [pow_add]; simp

theorem clog_two_succ_le_half (v : ℕ) : Nat.clog 2 (v + 1) ≤ 1 + v / 2 :=
  Nat.clog_le_of_le_pow (succ_le_two_pow_half v)

def cappedEB4HeightLocal (p e a : ℕ) : ℕ :=
  if 2 ≤ cappedValuation p e a then 1 + cappedValuation p e a / 2 else 0

def cappedEB4HeightWeight (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ p ∈ smallPrimeWindow T, cappedEB4HeightLocal p (e p) a

theorem cappedEB4HeightWeight_eq_sum (T : ℕ) (e : ℕ → ℕ) (a : ℕ) :
    cappedEB4HeightWeight T e a =
      ∑ p ∈ cappedSmallRepeated T e a, (1 + cappedValuation p (e p) a / 2) := by
  simp only [cappedEB4HeightWeight, cappedEB4HeightLocal, cappedSmallRepeated, sum_filter]

theorem cappedEB4Height_le_weight (T : ℕ) (e : ℕ → ℕ) (a : ℕ) :
    cappedSmallHeight (fun v => v + 1) 2 T e a ≤ cappedEB4HeightWeight T e a := by
  apply Nat.clog_le_of_le_pow
  apply max_le
  · exact Nat.one_le_pow _ _ (by norm_num)
  · unfold cappedSmallRemainder
    calc
      _ ≤ ∏ p ∈ cappedSmallRepeated T e a, 2 ^ (1 + cappedValuation p (e p) a / 2) := by
        exact prod_le_prod' fun p hp => succ_le_two_pow_half _
      _ = _ := by rw [prod_pow_eq_pow_sum, ← cappedEB4HeightWeight_eq_sum]

theorem cappedEB4HeightLocal_eq_indicators {p e : ℕ} (hp : Nat.Prime p)
    (he : 3 ≤ e) (a : ℕ) :
    (cappedEB4HeightLocal p e a : ℝ) =
      2 * (if p ^ 2 ∣ a then (1 : ℝ) else 0) +
        ∑ k ∈ Icc 2 ((e - 1) / 2), if p ^ (2 * k) ∣ a then (1 : ℝ) else 0 := by
  have hv := cappedValuation_le p e a
  have htwo : 2 ≤ cappedValuation p e a ↔ p ^ 2 ∣ a :=
    cappedValuation_ge_iff_dvd hp (by omega)
  have hfilter : (Icc 2 ((e - 1) / 2)).filter (fun k => p ^ (2 * k) ∣ a) =
      Icc 2 (cappedValuation p e a / 2) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk2, hke⟩, hdiv⟩
      have hke' : 2 * k ≤ e - 1 := by omega
      have hkv := (cappedValuation_ge_iff_dvd hp hke').mpr hdiv
      exact ⟨hk2, by omega⟩
    · rintro ⟨hk2, hkv⟩
      have hkv' : 2 * k ≤ cappedValuation p e a := by omega
      have hke' := hkv'.trans hv
      exact ⟨⟨hk2, by omega⟩, (cappedValuation_ge_iff_dvd hp hke').mp hkv'⟩
  have hnat : cappedEB4HeightLocal p e a =
      2 * (if p ^ 2 ∣ a then 1 else 0) +
        ((Icc 2 ((e - 1) / 2)).filter (fun k => p ^ (2 * k) ∣ a)).card := by
    rw [hfilter, Nat.card_Icc]
    unfold cappedEB4HeightLocal
    by_cases h : 2 ≤ cappedValuation p e a
    · simp only [if_pos h, if_pos (htwo.mp h)]
      omega
    · simp only [if_neg h, if_neg (fun hd => h (htwo.mpr hd))]
      omega
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hnat

theorem mean_cappedEB4HeightLocal {p e Q : ℕ} (hp : Nat.Prime p)
    (hQ : 0 < Q) (hpQ : p ^ e ∣ Q) (he : 3 ≤ e) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedEB4HeightLocal p e a : ℝ)) =
      2 / (p : ℝ) ^ 2 + ∑ k ∈ Icc 2 ((e - 1) / 2), 1 / (p : ℝ) ^ (2 * k) := by
  simp_rw [cappedEB4HeightLocal_eq_indicators hp he]
  rw [sum_add_distrib, mul_add]
  have htwo : p ^ 2 ∣ Q := (pow_dvd_pow p (by omega : 2 ≤ e)).trans hpQ
  have hm := mean_range_dvd_indicator hQ (pow_pos hp.pos 2) htwo
  have hfirst : (1 / (Q : ℝ)) *
      (∑ a ∈ range Q, 2 * (if p ^ 2 ∣ a then (1 : ℝ) else 0)) = 2 / (p : ℝ) ^ 2 := by
    rw [← mul_sum]
    calc
      _ = 2 * ((1 / (Q : ℝ)) * (∑ a ∈ range Q, if p ^ 2 ∣ a then (1 : ℝ) else 0)) := by ring
      _ = _ := by rw [hm, Nat.cast_pow]; ring
  rw [hfirst, sum_comm (s := range Q), mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hke : 2 * k ≤ e := by have h := (mem_Icc.mp hk).2; omega
  have hkQ : p ^ (2 * k) ∣ Q := (pow_dvd_pow p hke).trans hpQ
  simpa only [Nat.cast_pow] using mean_range_dvd_indicator hQ (pow_pos hp.pos (2 * k)) hkQ

theorem two_plus_geometric_le {x : ℝ} (hx : 1 < x) (L : ℕ) :
    2 / x + (∑ k ∈ Icc 2 L, 1 / x ^ k) ≤ 1 / x + 1 / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hset : Icc 2 L = Ico 2 (L + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have ht : (∑ k ∈ Icc 2 L, 1 / x ^ k) ≤ 1 / (x * (x - 1)) := by
    rw [hset]
    simp_rw [one_div, ← inv_pow]
    have hg := geom_sum_Ico_le_of_lt_one (m := 2) (n := L + 1)
      (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx)
    have heq : x⁻¹ ^ 2 / (1 - x⁻¹) = 1 / (x * (x - 1)) := by
      have hxm : x - 1 ≠ 0 := by linarith
      field_simp
    simpa only [one_div] using hg.trans_eq heq
  calc
    _ ≤ 2 / x + 1 / (x * (x - 1)) := add_le_add le_rfl ht
    _ = _ := by
      have hxm : x - 1 ≠ 0 := by linarith
      field_simp
      ring

theorem mean_cappedEB4HeightLocal_le {p e Q : ℕ} (hp : Nat.Prime p)
    (hQ : 0 < Q) (hpQ : p ^ e ∣ Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedEB4HeightLocal p e a : ℝ)) ≤
      1 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) ^ 2 - 1) := by
  by_cases he : 3 ≤ e
  · rw [mean_cappedEB4HeightLocal hp hQ hpQ he]
    simp_rw [pow_mul]
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact two_plus_geometric_le (by nlinarith : 1 < (p : ℝ) ^ 2) _
  · have hz (a) : cappedEB4HeightLocal p e a = 0 := by
      unfold cappedEB4HeightLocal
      have hv := cappedValuation_le p e a
      exact if_neg (by omega)
    simp only [hz, Nat.cast_zero, sum_const_zero, mul_zero]
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hden : 0 ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
    exact add_nonneg (by positivity) (div_nonneg (by norm_num) hden)

theorem mean_cappedEB4HeightWeight_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedEB4HeightWeight T e a : ℝ)) ≤ (3 / 2 : ℝ) := by
  unfold cappedEB4HeightWeight
  simp_rw [Nat.cast_sum]
  rw [sum_comm, mul_sum]
  apply le_trans _ (sum_smallPrime_EB4_height_le_three_halves T)
  exact sum_le_sum fun p hp =>
    mean_cappedEB4HeightLocal_le (mem_smallPrimeWindow.mp hp).1 hQpos (hQ p hp).2

theorem mean_cappedEB4Height_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight (fun v => v + 1) 2 T e a : ℝ)) ≤ (3 / 2 : ℝ) := by
  apply le_trans _ (mean_cappedEB4HeightWeight_le hQpos hQ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun a ha => by exact_mod_cast cappedEB4Height_le_weight T e a

theorem cappedEB4HeightWeight_periodic {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedEB4HeightWeight T e (a + Q) = cappedEB4HeightWeight T e a := by
  unfold cappedEB4HeightWeight
  apply sum_congr rfl
  intro p hp
  unfold cappedEB4HeightLocal
  rw [cappedValuation_periodic (hQ p hp).2]

theorem mean_cappedEB4HeightWeight_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedEB4HeightWeight T e (a + j) : ℝ)) ≤ (3 / 2 : ℝ) := by
  rw [sum_periodic_block Q (fun a => (cappedEB4HeightWeight T e a : ℝ))
    (fun a => congrArg Nat.cast (cappedEB4HeightWeight_periodic hQ a)) j]
  exact mean_cappedEB4HeightWeight_le hQpos hQ

theorem mean_cappedEB4Height_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight (fun v => v + 1) 2 T e (a + j) : ℝ)) ≤ (3 / 2 : ℝ) := by
  rw [sum_periodic_block Q (fun a => (cappedSmallHeight (fun v => v + 1) 2 T e a : ℝ))
    (fun a => congrArg Nat.cast (cappedSmallHeight_periodic (fun v => v + 1) 2 hQ a)) j]
  exact mean_cappedEB4Height_le hQpos hQ

end LambertDigits.Digits.Foundation.Resonant
