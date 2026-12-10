import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailDecay

/-! # Monotone enlargement and automatic selection of the fractional cutoff -/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology Classical

noncomputable section

theorem aSeriesFarTail_antitone {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (n : ℕ)
    {J K : ℕ} (hJK : J ≤ K) : aSeriesFarTail g B n K ≤ aSeriesFarTail g B n J := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have ht := summable_realFarTail_terms hb hs n J
  have hh := ht.sum_add_tsum_nat_add (K - J)
  have heq : (∑' q : ℕ, (g (n + J + (q + (K - J)) + 1) : ℝ) /
      (B : ℝ) ^ (J + (q + (K - J)) + 1)) = aSeriesFarTail g B n K := by
    apply tsum_congr
    intro q
    rw [show n + J + (q + (K - J)) + 1 = n + K + q + 1 by omega,
      show J + (q + (K - J)) + 1 = K + q + 1 by omega]
  rw [heq] at hh
  change (∑ q ∈ range (K - J), (g (n + J + q + 1) : ℝ) /
    (B : ℝ) ^ (J + q + 1)) + aSeriesFarTail g B n K = aSeriesFarTail g B n J at hh
  have hnonneg : 0 ≤ ∑ q ∈ range (K - J), (g (n + J + q + 1) : ℝ) /
      (B : ℝ) ^ (J + q + 1) := sum_nonneg (fun q hq => by positivity)
  linarith

theorem logarithmicTailCutoff_le_linear {b : ℝ} (hb : 1 < b) (N : ℕ) :
    (logarithmicTailCutoff b N : ℝ) ≤ (3 / Real.log b) * farTailLogScale N + 1 := by
  exact (Nat.ceil_lt_add_one (mul_nonneg
    (div_nonneg (by norm_num) (Real.log_pos hb).le) (farTailLogScale_nonneg N))).le

theorem profile_farTail_exception_tendsto_zero_of_larger_cutoff (G : ℕ → ℕ)
    (hG0 : G 0 = 1) {η C A δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hG1 : (G 1 : ℝ) ^ η ≤ 2)
    (hsmallA : A ^ η ≤ 3 / 2) (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v)
    {B : ℕ} (hB : 2 ≤ B) (hδ : 0 < δ) (J : ℕ → ℕ)
    (hJ : ∀ᶠ N in atTop, logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ J N) :
    Tendsto (fun N : ℕ => (((Ioc N (2 * N)).filter
      (fun n => δ < aSeriesFarTail (profileProduct G) B n (J N))).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hs := profile_series_summable G (b := (B : ℝ)) hG0 hη hη1 hC hA
    (by exact_mod_cast (by omega : 1 < B)) hG1 hsmallA hgrowth
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _
    (profile_farTail_exception_logarithmic_tendsto_zero G hG0 hη hη1 hC hA
      hG1 hsmallA hgrowth hB hδ)
  filter_upwards [hJ] with N hN
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
    (mem_filter.mp hn).2.trans_le (aSeriesFarTail_antitone hB hs n hN)⟩

theorem exists_fractional_cutoff_for_profile (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hG1 : 1 ≤ G 1) {C A : ℝ} (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) {B : ℕ} (hB : 2 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N : ℕ => (((Ioc N (2 * N)).filter (fun n =>
        δ < aSeriesFarTail (profileProduct G) B n
          (logarithmicTailCutoff ((B : ℝ) ^ η) N))).card : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, hsmallA, hsmallG⟩ := exists_small_fractional_exponent hA
    (show (1 : ℝ) ≤ G 1 by exact_mod_cast hG1)
  exact ⟨η, hη, hη1, fun δ hδ => profile_farTail_exception_logarithmic_tendsto_zero
    G hG0 hη hη1 hC (by linarith) hsmallG hsmallA hgrowth hB hδ⟩

end
end LambertDigits.Digits.Foundation.Resonant
