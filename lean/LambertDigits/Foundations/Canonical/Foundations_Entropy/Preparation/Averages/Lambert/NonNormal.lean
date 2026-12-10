import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Criterion

/-!
# Non-normality of reciprocally summable Lambert series

The zero-entropy theorem applies to arbitrary integer Lambert coefficients.
This file records its incompatibility with logarithmic and ordinary normality,
without restricting the support to primes.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Averages

open PrimeGapNormality.BFree

private theorem tendsto_nat_dyadicMean_of_tendsto_average
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) {c : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ m ∈ range n, a m) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ m ∈ dyadicSet (n : ℝ), a m) /
      (dyadicSet (n : ℝ)).card) atTop (𝓝 c) := by
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hcore := ((h.comp hdouble).const_mul 2).sub h
  have hboundary : Tendsto (fun n : ℕ => (a (2 * n) - a n) / n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact abs_le.mpr ⟨by linarith [ha0 (2 * n), ha1 n],
      by linarith [ha1 (2 * n), ha0 n]⟩
  have hlim := hcore.add hboundary
  have hval : 2 * c - c + 0 = c := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hset : dyadicSet (n : ℝ) = Ico (n + 1) (2 * n + 1) := by
    unfold dyadicSet
    rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast, Nat.floor_natCast]
    ext m
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset, Nat.card_Ico, show 2 * n + 1 - (n + 1) = n by omega,
    sum_Ico_eq_sub a (by omega : n + 1 ≤ 2 * n + 1),
    sum_range_succ, sum_range_succ]
  dsimp only [Function.comp_apply]
  push_cast
  field_simp [hn0]
  ring

/-- Ordinary normality gives uniform dyadic word frequencies at natural scales. -/
theorem tendsto_dyadicFreq_nat_of_isNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : IsNormal B α) (R v : ℕ) (hv : v < B ^ R) :
    Tendsto (fun n : ℕ => dyadicFreq B R α (n : ℝ) v)
      atTop (𝓝 ((B : ℝ) ^ R)⁻¹) := by
  classical
  let a : ℕ → ℝ := fun n => if wordCode B R ((B : ℝ) ^ n * α) = v then 1 else 0
  have ha0 : ∀ n, 0 ≤ a n := by intro n; dsimp [a]; split_ifs <;> norm_num
  have ha1 : ∀ n, a n ≤ 1 := by intro n; dsimp [a]; split_ifs <;> norm_num
  have hpref : Tendsto (fun n : ℕ => (∑ m ∈ range n, a m) / n)
      atTop (𝓝 ((B : ℝ) ^ R)⁻¹) := by
    simpa only [a, sum_boole,
      fract_mem_digitCylinder_iff (by omega : 0 < B)] using h R v hv
  simpa only [a, sum_boole, dyadicFreq] using
    tendsto_nat_dyadicMean_of_tendsto_average a ha0 ha1 hpref

/-- Ordinary normality forces full fixed-word entropy at natural dyadic scales. -/
theorem tendsto_blockEntropy_nat_dyadic_of_isNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : IsNormal B α) (R : ℕ) :
    Tendsto (fun n : ℕ => blockEntropy B R (dyadicFreq B R α (n : ℝ))) atTop
      (𝓝 (R * Real.log B / Real.log 2)) := by
  have hBR : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast (by omega : 0 < B)) R
  have hsum : Tendsto (fun n : ℕ =>
      ∑ v ∈ range (B ^ R), Real.negMulLog (dyadicFreq B R α (n : ℝ) v)) atTop
      (𝓝 (∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹))) := by
    refine tendsto_finsetSum _ fun v hv => ?_
    exact (Real.continuous_negMulLog.tendsto _).comp
      (tendsto_dyadicFreq_nat_of_isNormal hB h R v (mem_range.1 hv))
  have hval : ∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹) =
      R * Real.log B := by
    rw [sum_const, card_range, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [Real.log_inv, Real.log_pow, neg_mul_neg]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hBR.ne', one_mul]
  rw [hval] at hsum
  exact hsum.div_const (Real.log 2)

/-- A real number with zero dyadic word-entropy rate is not ordinary normal.
Only the nested eventual quantifiers of the existing zero-entropy theorem are used. -/
theorem not_isNormal_of_zeroEntropy_dyadic {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hzero : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R α N) ≤ ε * R) :
    ¬ IsNormal B α := by
  intro hnormal
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : 0 < Real.log B / Real.log 2 / 2 := by positivity
  obtain ⟨R, hR, hzeroR⟩ :=
    ((eventually_ge_atTop 1).and (hzero _ hη)).exists
  have hRR : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlt : Real.log B / Real.log 2 / 2 * R < R * Real.log B / Real.log 2 := by
    have hq : 0 < Real.log B / Real.log 2 := div_pos hlogB hlog2
    have heq : (R : ℝ) * Real.log B / Real.log 2 = R * (Real.log B / Real.log 2) := by ring
    rw [heq]
    nlinarith
  have hpositive := (tendsto_blockEntropy_nat_dyadic_of_isNormal hB hnormal R).eventually
    (lt_mem_nhds hlt)
  have hzeroNat :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hzeroR
  obtain ⟨n, hlow, hup⟩ := (hpositive.and hzeroNat).exists
  linarith

/-- An integer Lambert series with summable reciprocal absolute coefficients
cannot be logarithmically normal. -/
theorem not_isLogNormal_lambert_of_summable {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : Summable (fun q : ℕ => |(c q : ℝ)| / q)) :
    ¬ IsLogNormal B (lambert B c) := by
  intro hnormal
  obtain ⟨η, hη, hfreq⟩ := isLogNormal_imp_positiveEntropy hB hnormal
  have hzero := lemma_5_2_prefix hB hc η hη
  obtain ⟨R, hRfreq, hRev⟩ := (hfreq.and_eventually hzero).exists
  obtain ⟨X, hX1, hX2⟩ := (hRfreq.and_eventually hRev).exists
  linarith

/-- An integer Lambert series with summable reciprocal absolute coefficients
cannot be ordinary normal, for the unchanged normality predicate. -/
theorem not_isNormal_lambert_of_summable {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : Summable (fun q : ℕ => |(c q : ℝ)| / q)) :
    ¬ IsNormal B (lambert B c) := fun hnormal =>
  not_isLogNormal_lambert_of_summable hB hc (isNormal_imp_isLogNormal hnormal)

end LambertDigits.Averages
