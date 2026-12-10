import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DyadicScaleEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CanonicalWords

/-!
# Actual empirical word entropy implies unchanged ordinary normality

Every entropy here is formed from the true canonical floor words sampled
on the literal prefix or dyad. Dyadic convergence is transferred through
all integer prefix lengths, including odd endpoints, before invoking the
unchanged `BinaryObstruction.IsNormal` predicate.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

theorem dyadicMean_one_sub (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    dyadicMean N (fun n => 1 - f n) = 1 - dyadicMean N f := by
  have hc : (Ioc N (2*N)).card = N := by simp; omega
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [dyadicMean, Resonant.dyadicMean, sum_sub_distrib,
    sum_const, hc, nsmul_eq_mul, mul_one, sub_div, div_self hn0]

theorem positivePrefixMean_one_sub (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    positivePrefixMean (fun n => 1 - f n) N = 1 - positivePrefixMean f N := by
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [positivePrefixMean, Resonant.prefixMeanFromOne,
    Resonant.prefixSumFromOne, sum_sub_distrib, sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul, mul_one, sub_div, div_self hn0]

/-- The exact dyadic-to-prefix transfer, with every integer endpoint retained. -/
theorem tendsto_positivePrefixMean_of_dyadicMean (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : Tendsto (fun N => dyadicMean N f) atTop (𝓝 c)) :
    Tendsto (positivePrefixMean f) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : ∀ᶠ N in atTop, |dyadicMean N f - c| < ε / 4 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h) (ε/4) (by positivity)
  have hup : ∀ᶠ N in atTop, dyadicMean N f ≤ c + ε / 4 := by
    filter_upwards [hd] with N hN
    linarith [(abs_lt.mp hN).2]
  have hlow : ∀ᶠ N in atTop, dyadicMean N (fun n => 1-f n) ≤ 1-c+ε/4 := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with N hN hN0
    rw [dyadicMean_one_sub f hN0]
    linarith [(abs_lt.mp hN).1]
  have hpup := Resonant.prefix_mean_eventually_le_of_dyadic f hf1
    (C := c+ε/4) (by positivity) hup (epsilon := ε/4) (by positivity)
  have hplo := Resonant.prefix_mean_eventually_le_of_dyadic (fun n => 1-f n)
    (fun n => by linarith [hf0 n]) (C := 1-c+ε/4) (by linarith)
    hlow (epsilon := ε/4) (by positivity)
  filter_upwards [hpup, hplo, eventually_gt_atTop (0 : ℕ)] with N hu hl hN
  change positivePrefixMean (fun n => 1-f n) N ≤ 1-c+ε/4+ε/4 at hl
  change positivePrefixMean f N ≤ c+ε/4+ε/4 at hu
  rw [positivePrefixMean_one_sub f hN] at hl
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem positivePrefixSum_eq_range (f : ℕ → ℝ) (N : ℕ) :
    Resonant.prefixSumFromOne f N = (∑ n ∈ range (N+1), f n) - f 0 := by
  induction N with
  | zero => simp [Resonant.prefixSumFromOne]
  | succ N ih =>
    unfold Resonant.prefixSumFromOne at ih ⊢
    rw [sum_Ioc_succ_top (Nat.zero_le N), ih, sum_range_succ (n := N+1)]
    ring

theorem tendsto_rangeMean_of_positivePrefixMean (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) {c : ℝ}
    (h : Tendsto (positivePrefixMean f) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ n ∈ range N, f n) / (N : ℝ)) atTop (𝓝 c) := by
  have hcorr : Tendsto (fun N : ℕ => (f 0 - f N) / N) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N => ?_) tendsto_one_div_atTop_nhds_zero_nat
    have hden : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_div, hden]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact abs_le.mpr ⟨by linarith [hf0 0, hf1 N], by linarith [hf1 0, hf0 N]⟩
  have hs := h.add hcorr
  rw [add_zero] at hs
  apply hs.congr' (Eventually.of_forall fun N => ?_)
  unfold positivePrefixMean Resonant.prefixMeanFromOne
  rw [← add_div, positivePrefixSum_eq_range, sum_range_succ]
  congr 1
  ring

theorem prefixLaw_tendsto_of_dyadicLaw {α : Type*} [DecidableEq α]
    (X : ℕ → α) (a : α) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : Tendsto (fun N => dyadicLaw X N a) atTop (𝓝 c)) :
    Tendsto (fun N => prefixLaw X N a) atTop (𝓝 c) := by
  let f : ℕ → ℝ := fun n => if X n = a then 1 else 0
  have hf0 : ∀ n, 0 ≤ f n := by intro n; dsimp [f]; split <;> norm_num
  have hf1 : ∀ n, f n ≤ 1 := by intro n; dsimp [f]; split <;> norm_num
  have hd : Tendsto (fun N => dyadicMean N f) atTop (𝓝 c) := by
    simpa only [dyadicLaw_eq_mean] using h
  have hp := tendsto_rangeMean_of_positivePrefixMean f hf0 hf1
    (tendsto_positivePrefixMean_of_dyadicMean f hf0 hf1 hc0 hc1 hd)
  simpa only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, prefixLaw] using hp

/-- Ordinary normality from the true dyadic finite-word entropies. -/
theorem isNormal_of_dyadicWordEntropy {B : ℕ} (hB : 0 < B) (x : ℝ)
    (h : ∀ r : ℕ, 0 < r → Tendsto
      (fun N => dyadicEntropy (orbitWord hB r x) N) atTop (𝓝 (r * log B))) :
    BinaryObstruction.IsNormal B x := by
  intro r d hd
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hd0 : d = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hd
    subst d
    simp only [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz (n : ℕ) : BinaryObstruction.wordAt B 0 x n = 0 := by
      simpa only [wordCode_shift_eq_wordAt] using wordCode_zero B ((B : ℝ)^n*x)
    simp only [hz, filter_true, card_range, div_self hn0, div_one]
  · letI : NeZero (B^r) := ⟨(pow_pos hB r).ne'⟩
    have hH : Tendsto (fun N => finiteEntropy (dyadicLaw (orbitWord hB r x) N))
        atTop (𝓝 (log (Fintype.card (Fin (B^r))))) := by
      simpa only [dyadicEntropy, Fintype.card_fin, Nat.cast_pow, Real.log_pow] using h r hr
    have hsum : ∀ᶠ N : ℕ in atTop, ∑ a, dyadicLaw (orbitWord hB r x) N a = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact sum_dyadicLaw _ hN
    have hlaw := law_tendsto_uniform_of_entropy _ (dyadicLaw_nonneg _) hsum hH
      (⟨d, hd⟩ : Fin (B^r))
    have hc0 : 0 ≤ 1 / (Fintype.card (Fin (B^r)) : ℝ) := by positivity
    have hc1 : 1 / (Fintype.card (Fin (B^r)) : ℝ) ≤ 1 := by
      have hbr : 1 ≤ B^r := pow_pos hB r
      have hbrR : (1 : ℝ) ≤ B^r := by exact_mod_cast hbr
      simpa only [Fintype.card_fin, Nat.cast_pow, div_one] using one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 1) hbrR
    have hp := prefixLaw_tendsto_of_dyadicLaw (orbitWord hB r x)
      (⟨d, hd⟩ : Fin (B^r)) hc0 hc1 hlaw
    have hcodes (n : ℕ) : orbitWord hB r x n = ⟨d, hd⟩ ↔ BinaryObstruction.wordAt B r x n = d := by
      rw [Fin.ext_iff]
      rfl
    simpa only [prefixLaw, hcodes, Fintype.card_fin, Nat.cast_pow] using hp

/-- The corresponding direct prefix criterion. -/
theorem isNormal_of_prefixWordEntropy {B : ℕ} (hB : 0 < B) (x : ℝ)
    (h : ∀ r : ℕ, Tendsto (fun N => prefixEntropy (orbitWord hB r x) N)
      atTop (𝓝 (r * log B))) : BinaryObstruction.IsNormal B x := by
  intro r d hd
  letI : NeZero (B^r) := ⟨(pow_pos hB r).ne'⟩
  have hH : Tendsto (fun N => finiteEntropy (prefixLaw (orbitWord hB r x) N))
      atTop (𝓝 (log (Fintype.card (Fin (B^r))))) := by
    simpa only [prefixEntropy, Fintype.card_fin, Nat.cast_pow, Real.log_pow] using h r
  have hsum : ∀ᶠ N : ℕ in atTop, ∑ a, prefixLaw (orbitWord hB r x) N a = 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact sum_prefixLaw _ hN
  have hp := law_tendsto_uniform_of_entropy _ (prefixLaw_nonneg _) hsum hH
    (⟨d, hd⟩ : Fin (B^r))
  have hcodes (n : ℕ) : orbitWord hB r x n = ⟨d, hd⟩ ↔ BinaryObstruction.wordAt B r x n = d := by
    rw [Fin.ext_iff]
    rfl
  simpa only [prefixLaw, hcodes, Fintype.card_fin, Nat.cast_pow] using hp

end
end LambertDigits.Digits.Foundation.EntropyTransfer
