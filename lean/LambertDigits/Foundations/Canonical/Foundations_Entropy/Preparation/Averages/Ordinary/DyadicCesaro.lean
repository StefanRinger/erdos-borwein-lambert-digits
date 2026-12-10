import LambertDigits.Averages.Basic.LogAverage
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Defs

/-! # From dyadic means to ordinary averages

An eventual error of size epsilon on every dyadic block
therefore gives an error bounded by epsilon times the prefix length plus
a fixed constant. The final boundary correction uses exactly range N.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The dyadic block ending at a natural number has exact integer endpoints. -/
theorem dyadicSet_half_nat (n : ℕ) :
    dyadicSet ((n : ℝ) / 2) = Ioc (n / 2) n := by
  unfold dyadicSet
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
    Nat.floor_natCast, Nat.floor_div_ofNat, Nat.floor_natCast]

/-- Uniform dyadic errors accumulate to a linear prefix error plus a constant. -/
theorem exists_prefix_error_bound_of_dyadic_tendsto
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) {c : ℝ}
    (h : Tendsto (fun Y : ℝ => (∑ m ∈ dyadicSet Y, a m) / (dyadicSet Y).card)
      atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |(∑ m ∈ Icc 1 n, a m) - c * n| ≤ ε * n + C := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (h.comp ht) ε hε
  let n₁ : ℕ := max n₀ 1
  let C : ℝ := (1 + |c|) * n₁
  let S : ℕ → ℝ := fun n => ∑ m ∈ Icc 1 n, a m
  have hS (n : ℕ) : 0 ≤ S n ∧ S n ≤ n := by
    refine ⟨sum_nonneg fun m _ => ha0 m, ?_⟩
    calc S n ≤ ∑ _m ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun m _ => ha1 m
      _ = n := by simp
  refine ⟨C, ?_⟩
  intro n
  change |S n - c * n| ≤ ε * n + C
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n₁ ≤ n
    · have hn0 : n₀ ≤ n := (le_max_left n₀ 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right n₀ 1).trans hn
      have hm : n / 2 < n := by omega
      have hq : (0 : ℝ) < (n : ℝ) - (n / 2 : ℕ) := by
        have hmR : ((n / 2 : ℕ) : ℝ) < n := by exact_mod_cast hm
        linarith
      have hmean := hn₀ n hn0
      rw [Real.dist_eq] at hmean
      change |(∑ m ∈ dyadicSet ((n : ℝ) / 2), a m) /
        (dyadicSet ((n : ℝ) / 2)).card - c| < ε at hmean
      rw [dyadicSet_half_nat, Nat.card_Ioc, Nat.cast_sub hm.le] at hmean
      have hblock :
          |(∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ))| ≤
            ε * ((n : ℝ) - (n / 2 : ℕ)) := by
        calc
          _ = |((∑ m ∈ Ioc (n / 2) n, a m) / ((n : ℝ) - (n / 2 : ℕ)) - c) *
              ((n : ℝ) - (n / 2 : ℕ))| := by
                congr 1
                field_simp
          _ = |(∑ m ∈ Ioc (n / 2) n, a m) /
              ((n : ℝ) - (n / 2 : ℕ)) - c| * ((n : ℝ) - (n / 2 : ℕ)) := by
                rw [abs_mul, abs_of_pos hq]
          _ ≤ _ := mul_le_mul_of_nonneg_right hmean.le hq.le
      have hu : Icc 1 (n / 2) ∪ Ioc (n / 2) n = Icc 1 n := by
        ext m
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      have hd : Disjoint (Icc 1 (n / 2)) (Ioc (n / 2) n) := by
        apply disjoint_left.mpr
        intro m hm1 hm2
        simp only [mem_Icc, mem_Ioc] at hm1 hm2
        omega
      have hsplit : S n = S (n / 2) + ∑ m ∈ Ioc (n / 2) n, a m := by
        dsimp [S]
        rw [← hu, sum_union hd]
      calc
        |S n - c * n| =
            |(S (n / 2) - c * (n / 2 : ℕ)) +
              ((∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ)))| := by
                rw [hsplit]
                congr 1
                ring
        _ ≤ |S (n / 2) - c * (n / 2 : ℕ)| +
            |(∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ))| :=
          abs_add_le _ _
        _ ≤ (ε * (n / 2 : ℕ) + C) + ε * ((n : ℝ) - (n / 2 : ℕ)) :=
          add_le_add (ih (n / 2) hm) hblock
        _ = ε * n + C := by ring
    · have hn' : (n : ℝ) ≤ n₁ := by exact_mod_cast (show n ≤ n₁ by omega)
      calc
        |S n - c * n| ≤ |S n| + |c * n| := abs_sub _ _
        _ = S n + |c| * n := by
          rw [abs_of_nonneg (hS n).1, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
        _ ≤ (1 + |c|) * n := by nlinarith [(hS n).2]
        _ ≤ C := mul_le_mul_of_nonneg_left hn' (by positivity)
        _ ≤ ε * n + C := by
          have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
          linarith

/-- Convergence on every real dyadic scale implies ordinary Cesaro convergence. -/
theorem tendsto_average_of_dyadic_tendsto
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) {c : ℝ}
    (h : Tendsto (fun Y : ℝ => (∑ m ∈ dyadicSet Y, a m) / (dyadicSet Y).card)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, a m) / n) atTop (𝓝 c) := by
  let S : ℕ → ℝ := fun n => ∑ m ∈ Icc 1 n, a m
  have hpref : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨C, hC⟩ := exists_prefix_error_bound_of_dyadic_tendsto a ha0 ha1 h
      (ε := ε / 2) (by positivity)
    have hlim : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul C
    filter_upwards [hlim.eventually_lt_const (show 0 < ε / 2 by positivity),
      eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.dist_eq, show S n / n - c = (S n - c * n) / n by
      field_simp, abs_div, abs_of_pos hnpos]
    calc
      |S n - c * n| / n ≤ (ε / 2 * n + C) / n :=
        div_le_div_of_nonneg_right (hC n) hnpos.le
      _ = ε / 2 + C / n := by field_simp
      _ < ε := by linarith
  have hS_eq (n : ℕ) : S n = (∑ m ∈ range (n + 1), a m) - a 0 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      dsimp [S] at ih ⊢
      rw [sum_Icc_succ_top (by omega), ih, sum_range_succ (n := n + 1)]
      ring
  have hcorr : Tendsto (fun n : ℕ => (a 0 - a n) / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact abs_le.mpr ⟨by linarith [ha0 0, ha1 n], by linarith [ha1 0, ha0 n]⟩
  have hsum := hpref.add hcorr
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  rw [← add_div, hS_eq, sum_range_succ]
  congr 1
  ring

/-- Uniform dyadic word frequencies imply the unchanged standard IsNormal
definition, including its range N convention and its empty word. -/
theorem isNormal_of_dyadicFreq_tendsto {B : ℕ} (hB : 2 ≤ B) (α : ℝ)
    (h : ∀ r : ℕ, 1 ≤ r → ∀ v : ℕ, v < B ^ r →
      Tendsto (fun Y : ℝ => dyadicFreq B r α Y v) atTop (𝓝 ((B : ℝ) ^ r)⁻¹)) :
    PrimeGapNormality.BFree.IsNormal B α := by
  classical
  have hB0 : 0 < B := by omega
  intro r v hv
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hv0 : v = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hv
    subst v
    simp only [pow_zero, inv_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [fract_mem_digitCylinder_iff hB0, wordCode_zero,
      filter_true, card_range, div_self hn0]
  · let a : ℕ → ℝ := fun n => if wordCode B r ((B : ℝ) ^ n * α) = v then 1 else 0
    have ha0 : ∀ n, 0 ≤ a n := by intro n; dsimp [a]; split_ifs <;> norm_num
    have ha1 : ∀ n, a n ≤ 1 := by intro n; dsimp [a]; split_ifs <;> norm_num
    have hd : Tendsto
        (fun Y : ℝ => (∑ m ∈ dyadicSet Y, a m) / (dyadicSet Y).card)
        atTop (𝓝 ((B : ℝ) ^ r)⁻¹) := by
      simpa only [a, sum_boole, dyadicFreq] using h r hr v hv
    have havg := tendsto_average_of_dyadic_tendsto a ha0 ha1 hd
    simpa only [a, sum_boole, fract_mem_digitCylinder_iff hB0] using havg

end LambertDigits.Averages
