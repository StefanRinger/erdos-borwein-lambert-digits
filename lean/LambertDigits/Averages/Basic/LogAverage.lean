import LambertDigits.Averages.Basic.Harmonic

/-! # Ordinary averages imply logarithmic averages

If `(1/N) ∑_{n<N} a_n → c` for a sequence with `0 ≤ a_n ≤ 1`, then
`(1/log X) ∑_{1≤m≤X} a_m/m → c`.  Used for "normal ⇒ logarithmically normal", hence
"not logarithmically normal ⇒ not normal" in Theorem.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

/-- Abel identity: `∑_{1≤m≤X} a_m/m = S_X/X + ∑_{1≤k<X} S_k/(k(k+1))` with
`S_k = ∑_{1≤m≤k} a_m`. -/
theorem abel_identity (a : ℕ → ℝ) :
    ∀ X, 1 ≤ X → ∑ m ∈ Icc 1 X, a m / m =
      (∑ m ∈ Icc 1 X, a m) / X +
        ∑ k ∈ Ico 1 X, (∑ m ∈ Icc 1 k, a m) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ X hX ih =>
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Ico_succ_top hX, ih]
    push_cast
    field_simp
    ring

/-- Ordinary convergence implies logarithmic convergence (paper Theorem).
-/
theorem tendsto_logAvg_of_tendsto_avg (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {c : ℝ} (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / N) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ m ∈ Icc 1 X, a m / m) / Real.log X) atTop (𝓝 c) := by
  set S : ℕ → ℝ := fun k => ∑ m ∈ Icc 1 k, a m with hSdef
  have hS_eq : ∀ k, S k = (∑ n ∈ range (k + 1), a n) - a 0 := by
    intro k
    induction k with
    | zero =>
      simp only [hSdef]
      rw [Finset.Icc_eq_empty (by norm_num), sum_empty, zero_add, sum_range_one, sub_self]
    | succ k ih =>
      simp only [hSdef] at ih ⊢
      rw [sum_Icc_succ_top (by omega), ih, sum_range_succ (n := k + 1)]
      ring
  have hS_bounds : ∀ k, 0 ≤ S k ∧ S k ≤ k := by
    intro k
    refine ⟨sum_nonneg fun m _ => ha0 m, ?_⟩
    calc S k ≤ ∑ m ∈ Icc 1 k, (1 : ℝ) := sum_le_sum fun m _ => ha1 m
      _ = k := by simp
  
  have hu : Tendsto (fun k : ℕ => S k / k) atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ => (∑ n ∈ range (k + 1), a n) / ((k : ℝ) + 1)) atTop
        (𝓝 c) := by
      have h' := h.comp (tendsto_add_atTop_nat 1)
      refine h'.congr' (Eventually.of_forall fun k => ?_)
      simp [Function.comp]
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (k : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      field_simp
    have h3 : Tendsto (fun k : ℕ => a 0 / k) atTop (𝓝 0) := by
      have h' := tendsto_one_div_atTop_nhds_zero_nat.const_mul (a 0)
      rw [mul_zero] at h'
      refine h'.congr' (Eventually.of_forall fun k => ?_)
      simp [div_eq_mul_inv]
    have h4 := (h1.mul h2).sub h3
    rw [mul_one, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hS_eq]
    field_simp
  
  have hD : Tendsto (fun X : ℕ => ((∑ m ∈ Icc 1 X, a m / m) - c * harm X) / Real.log X)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 hu (ε / 4) (by positivity)
    set C : ℝ := (1 + |c|) * ((k₀ : ℝ) + 1) with hC
    have hlim : Tendsto (fun X : ℕ => C / Real.log X) atTop (𝓝 0) := by
      have h' := tendsto_log_natCast_atTop.inv_tendsto_atTop.const_mul C
      rw [mul_zero] at h'
      refine h'.congr' (Eventually.of_forall fun X => ?_)
      simp [div_eq_mul_inv]
    have hev1 := hlim.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)
    have hev2 := tendsto_harm_div_log.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hev1.and (hev2.and (eventually_ge_atTop 2)))
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hC1, hH2, hX2⟩ := hX₀ X hX
    have hX1 : 1 ≤ X := by omega
    have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    
    have hdecomp : (∑ m ∈ Icc 1 X, a m / m) - c * harm X =
        (S X / X - c) + ∑ k ∈ Ico 1 X, (S k / k - c) / ((k : ℝ) + 1) := by
      simp only [hSdef]
      rw [abel_identity a X hX1, ← one_add_sum_Ico_eq_harm X hX1]
      have hterm : ∀ k ∈ Ico 1 X, ((∑ m ∈ Icc 1 k, a m) / k - c) / ((k : ℝ) + 1) =
          (∑ m ∈ Icc 1 k, a m) / ((k : ℝ) * ((k : ℝ) + 1)) - c * (1 / ((k : ℝ) + 1)) := by
        intro k _
        simp only [sub_div, div_div, mul_one_div]
      rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
      ring
    
    have hsum : |∑ k ∈ Ico 1 X, (S k / k - c) / ((k : ℝ) + 1)| ≤
        (1 + |c|) * k₀ + ε / 4 * harm X := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Ico 1 X, |(S k / k - c) / ((k : ℝ) + 1)| ≤
          (if k < k₀ then (1 + |c|) else 0) + ε / 4 / ((k : ℝ) + 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (mem_Ico.1 hk).1
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hk1' : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        split_ifs with hlt
        · have hu1 : |S k / k| ≤ 1 := by
            rw [abs_of_nonneg (div_nonneg (hS_bounds k).1 hkpos.le), div_le_one hkpos]
            exact (hS_bounds k).2
          have hdiff : |S k / k - c| ≤ 1 + |c| :=
            (abs_sub _ _).trans (by linarith)
          have hdiv : |S k / k - c| / ((k : ℝ) + 1) ≤ |S k / k - c| :=
            div_le_self (abs_nonneg _) hk1'
          have : 0 ≤ ε / 4 / ((k : ℝ) + 1) := by positivity
          linarith
        · have hk₀' : k₀ ≤ k := by omega
          have hd := hk₀ k hk₀'
          rw [Real.dist_eq] at hd
          rw [zero_add]
          exact div_le_div_of_nonneg_right hd.le (by positivity)
      refine (sum_le_sum hterm).trans ?_
      rw [sum_add_distrib]
      have hA : ∑ k ∈ Ico 1 X, (if k < k₀ then (1 + |c|) else 0) ≤ (1 + |c|) * k₀ := by
        rw [← sum_filter]
        calc ∑ k ∈ Ico 1 X with k < k₀, (1 + |c|)
            ≤ ∑ k ∈ range k₀, (1 + |c|) := by
              refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
              exact mem_range.2 (mem_filter.1 hk).2
          _ = (1 + |c|) * k₀ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      have hB : ∑ k ∈ Ico 1 X, ε / 4 / ((k : ℝ) + 1) ≤ ε / 4 * harm X := by
        have heq : ∑ k ∈ Ico 1 X, ε / 4 / ((k : ℝ) + 1) =
            ε / 4 * ∑ k ∈ Ico 1 X, (1 : ℝ) / ((k : ℝ) + 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          ring
        rw [heq]
        have hh := one_add_sum_Ico_eq_harm X hX1
        have : 0 ≤ ε / 4 := by positivity
        nlinarith
      linarith
    have hSX : |S X / X - c| ≤ 1 + |c| := by
      have hXpos : (0 : ℝ) < X := by linarith
      have hu1 : |S X / X| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (hS_bounds X).1 hXpos.le), div_le_one hXpos]
        exact (hS_bounds X).2
      exact (abs_sub _ _).trans (by linarith)
    have hDabs : |(∑ m ∈ Icc 1 X, a m / m) - c * harm X| ≤ C + ε / 4 * harm X := by
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      have : (1 + |c|) + (1 + |c|) * k₀ = C := by rw [hC]; ring
      linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog, div_lt_iff₀ hlog]
    have hC' : C < ε / 4 * Real.log X := by
      rwa [div_lt_iff₀ hlog] at hC1
    have hH' : harm X < 2 * Real.log X := by
      rwa [div_lt_iff₀ hlog] at hH2
    nlinarith [mul_lt_mul_of_pos_left hH' (by positivity : (0 : ℝ) < ε / 4)]
  have hmain := hD.add (tendsto_harm_div_log.const_mul c)
  rw [zero_add, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards with X
  ring

end LambertDigits.Averages
