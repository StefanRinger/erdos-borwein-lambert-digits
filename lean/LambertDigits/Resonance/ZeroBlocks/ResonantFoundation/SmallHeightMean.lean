import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AProfileAveraging
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightSeries

/-!
# A convergent actual residue mean for the noncanonical small-factor height

Only repeated small-prime valuations contribute.  The capped valuation at
residue zero is retained throughout.  A literal prime-power indicator
expansion provides the finite CRT expectation, including small caps.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem cappedValuation_le (p e a : ℕ) : cappedValuation p e a ≤ e - 1 := by
  have h := card_le_card (filter_subset (fun k => p ^ k ∣ a) (Icc 1 (e - 1)))
  simpa only [cappedValuation, Nat.card_Icc, Nat.add_sub_cancel] using h

theorem cappedValuation_ge_iff_dvd {p e a k : ℕ} (hp : Nat.Prime p)
    (hk : k ≤ e - 1) : k ≤ cappedValuation p e a ↔ p ^ k ∣ a := by
  by_cases ha : a = 0
  · subst a
    simp [cappedValuation_zero, hk]
  · rw [cappedValuation_eq_min hp ha, le_min_iff]
    exact ⟨fun h => (hp.pow_dvd_iff_le_factorization ha).mpr h.1,
      fun h => ⟨(hp.pow_dvd_iff_le_factorization ha).mp h, hk⟩⟩

def cappedRepeatedWeight (p e a : ℕ) : ℕ :=
  if 2 ≤ cappedValuation p e a then cappedValuation p e a else 0

def cappedSmallRepeatedWeight (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ p ∈ smallPrimeWindow T, cappedRepeatedWeight p (e p) a

theorem cappedSmallRepeatedWeight_eq_sum (T : ℕ) (e : ℕ → ℕ) (a : ℕ) :
    cappedSmallRepeatedWeight T e a =
      ∑ p ∈ cappedSmallRepeated T e a, cappedValuation p (e p) a := by
  simp only [cappedSmallRepeatedWeight, cappedSmallRepeated, sum_filter, cappedRepeatedWeight]

theorem cappedSmallHeight_le_repeatedWeight (G : ℕ → ℕ) (c K T : ℕ)
    (e : ℕ → ℕ) (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v)) (a : ℕ) :
    cappedSmallHeight G c T e a ≤ K * cappedSmallRepeatedWeight T e a := by
  apply Nat.clog_le_of_le_pow
  apply max_le
  · exact Nat.one_le_pow _ _ hc
  · unfold cappedSmallRemainder
    calc
      _ ≤ ∏ p ∈ cappedSmallRepeated T e a, c ^ (K * cappedValuation p (e p) a) := by
        exact prod_le_prod' fun p hp => hG _ (mem_filter.mp hp).2
      _ = c ^ (K * cappedSmallRepeatedWeight T e a) := by
        rw [prod_pow_eq_pow_sum, ← mul_sum, ← cappedSmallRepeatedWeight_eq_sum]

theorem cappedRepeatedWeight_eq_indicators {p e : ℕ} (hp : Nat.Prime p)
    (he : 3 ≤ e) (a : ℕ) :
    (cappedRepeatedWeight p e a : ℝ) =
      2 * (if p ^ 2 ∣ a then (1 : ℝ) else 0) +
        ∑ k ∈ Icc 3 (e - 1), if p ^ k ∣ a then (1 : ℝ) else 0 := by
  have hv := cappedValuation_le p e a
  have htwo : 2 ≤ cappedValuation p e a ↔ p ^ 2 ∣ a :=
    cappedValuation_ge_iff_dvd hp (by omega)
  have hfilter : (Icc 3 (e - 1)).filter (fun k => p ^ k ∣ a) =
      Icc 3 (cappedValuation p e a) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk3, hke⟩, hdiv⟩
      exact ⟨hk3, (cappedValuation_ge_iff_dvd hp hke).mpr hdiv⟩
    · rintro ⟨hk3, hkv⟩
      have hke := hkv.trans hv
      exact ⟨⟨hk3, hke⟩, (cappedValuation_ge_iff_dvd hp hke).mp hkv⟩
  have hnat : cappedRepeatedWeight p e a =
      2 * (if p ^ 2 ∣ a then 1 else 0) + ((Icc 3 (e - 1)).filter (fun k => p ^ k ∣ a)).card := by
    rw [hfilter, Nat.card_Icc]
    unfold cappedRepeatedWeight
    by_cases h : 2 ≤ cappedValuation p e a
    · simp only [if_pos h, if_pos (htwo.mp h)]
      omega
    · simp only [if_neg h, if_neg (fun hd => h (htwo.mpr hd))]
      omega
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hnat

theorem mean_range_dvd_indicator {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d) (hdQ : d ∣ Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, if d ∣ a then (1 : ℝ) else 0) = 1 / d := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, range_dvd_card_of_dvd hd hdQ]
  rw [Nat.cast_div hdQ (by exact_mod_cast hd.ne')]
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp

theorem mean_cappedRepeatedWeight {p e Q : ℕ} (hp : Nat.Prime p)
    (hQ : 0 < Q) (hpQ : p ^ e ∣ Q) (he : 3 ≤ e) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedRepeatedWeight p e a : ℝ)) =
      2 / (p : ℝ) ^ 2 + ∑ k ∈ Icc 3 (e - 1), 1 / (p : ℝ) ^ k := by
  simp_rw [cappedRepeatedWeight_eq_indicators hp he]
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
  have hkQ : p ^ k ∣ Q := (pow_dvd_pow p ((mem_Icc.mp hk).2.trans (Nat.sub_le e 1))).trans hpQ
  simpa only [Nat.cast_pow] using mean_range_dvd_indicator hQ (pow_pos hp.pos k) hkQ

theorem repeated_geometric_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    2 / (p : ℝ) ^ 2 + (∑ k ∈ Icc 3 (e - 1), 1 / (p : ℝ) ^ k) ≤ 3 / (p : ℝ) ^ 2 := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hset : Icc 3 (e - 1) = Ico 3 e := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have ht : (∑ k ∈ Icc 3 (e - 1), 1 / (p : ℝ) ^ k) ≤
      1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
    rw [hset]
    simp_rw [one_div, ← inv_pow]
    have hg := geom_sum_Ico_le_of_lt_one (m := 3) (n := e)
      (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hpr)
    have heq : (p : ℝ)⁻¹ ^ 3 / (1 - (p : ℝ)⁻¹) =
        1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
      have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    simpa only [one_div] using hg.trans_eq heq
  have hden : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [sq_nonneg (p : ℝ)]
  have htail := ht.trans (one_div_le_one_div_of_le (by positivity : 0 < (p : ℝ) ^ 2) hden)
  calc
    _ ≤ 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 := add_le_add le_rfl htail
    _ = _ := by ring

theorem mean_cappedRepeatedWeight_le {p e Q : ℕ} (hp : Nat.Prime p)
    (hQ : 0 < Q) (hpQ : p ^ e ∣ Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedRepeatedWeight p e a : ℝ)) ≤ 3 / (p : ℝ) ^ 2 := by
  by_cases he : 3 ≤ e
  · rw [mean_cappedRepeatedWeight hp hQ hpQ he]
    exact repeated_geometric_le hp.two_le e
  · have hz (a) : cappedRepeatedWeight p e a = 0 := by
      unfold cappedRepeatedWeight
      have hv := cappedValuation_le p e a
      exact if_neg (by omega)
    simp only [hz, Nat.cast_zero, sum_const_zero, mul_zero]
    positivity

theorem mean_cappedSmallRepeatedWeight_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallRepeatedWeight T e a : ℝ)) ≤
      3 * (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2) := by
  unfold cappedSmallRepeatedWeight
  simp_rw [Nat.cast_sum]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  simpa only [div_eq_mul_inv, one_mul] using
    mean_cappedRepeatedWeight_le (mem_smallPrimeWindow.mp hp).1 hQpos (hQ p hp).2

theorem mean_cappedSmallHeight_le_prime_sum (G : ℕ → ℕ) (c K : ℕ)
    {T Q : ℕ} {e : ℕ → ℕ} (hc : 1 ≤ c)
    (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤
      3 * K * (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2) := by
  have hpoint : (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤
      (K : ℝ) * (∑ a ∈ range Q, (cappedSmallRepeatedWeight T e a : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    exact_mod_cast cappedSmallHeight_le_repeatedWeight G c K T e hc hG a
  have hm := mul_le_mul_of_nonneg_left hpoint (show 0 ≤ 1 / (Q : ℝ) by positivity)
  have hg := mul_le_mul_of_nonneg_left (mean_cappedSmallRepeatedWeight_le hQpos hQ) (Nat.cast_nonneg K)
  calc
    _ ≤ (1 / (Q : ℝ)) * ((K : ℝ) * (∑ a ∈ range Q, (cappedSmallRepeatedWeight T e a : ℝ))) := hm
    _ = (K : ℝ) * ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallRepeatedWeight T e a : ℝ))) := by ring
    _ ≤ (K : ℝ) * (3 * (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2)) := hg
    _ = _ := by ring

theorem mean_cappedSmallHeight_le (G : ℕ → ℕ) (c K : ℕ)
    {T Q : ℕ} {e : ℕ → ℕ} (hc : 1 ≤ c)
    (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ 3 * K := by
  apply (mean_cappedSmallHeight_le_prime_sum G c K hc hG hQpos hQ).trans
  have hs : (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2) ≤ 1 :=
    (sum_smallPrime_inv_sq_le_three_quarters T).trans (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 * (K : ℝ) by positivity)

end LambertDigits.Digits.Foundation.Resonant
