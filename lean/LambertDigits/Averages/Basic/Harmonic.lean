import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Harmonic sums and summation by parts

* `harm X = ∑_{1 ≤ m ≤ X} 1/m` (real), with `log (X+1) ≤ harm X ≤ 1 + log X` and
  `harm X / log X → 1`.
* `abel_upper`: if `∑_{n ≤ N} f n ≤ δ N` for all `N ≥ 1` (`f ≥ 0`), then
  `∑_{a < n ≤ c} f n / n ≤ δ (1 + ∑_{a < k < c} 1/(k+1))`.  This is the summation by parts
  in the proof of Lemma, `(5.2)`, and of the prefix case of Lemma.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

/-- `harm X = ∑_{m=1}^{X} 1/m`. -/
noncomputable def harm (X : ℕ) : ℝ := ∑ m ∈ Icc 1 X, (1 : ℝ) / m

/-- The empty harmonic sum vanishes (paper Lemma).
-/
theorem harm_zero : harm 0 = 0 := by
  unfold harm
  rw [Finset.Icc_eq_empty (by norm_num), sum_empty]

/-- The finite real sum agrees with Mathlib's harmonic numbers (paper Lemma).
-/
theorem harm_eq_harmonic (X : ℕ) : harm X = (harmonic X : ℝ) := by
  rw [harmonic_eq_sum_Icc, harm]
  push_cast
  simp [one_div]

/-- The logarithm bounds the harmonic sum from below (paper Lemma).
-/
theorem log_succ_le_harm (X : ℕ) : Real.log ((X : ℝ) + 1) ≤ harm X := by
  rw [harm_eq_harmonic]
  have h := log_add_one_le_harmonic X
  push_cast at h
  exact h

/-- The harmonic sum is at most one plus the logarithm (paper Lemma).
-/
theorem harm_le_one_add_log (X : ℕ) : harm X ≤ 1 + Real.log X := by
  rw [harm_eq_harmonic]
  exact harmonic_le_one_add_log X

/-- Harmonic weights have nonnegative total mass (paper Lemma).
-/
theorem harm_nonneg (X : ℕ) : 0 ≤ harm X :=
  sum_nonneg fun m _ => by positivity

/-- A nonempty harmonic prefix has positive mass (paper Lemma).
-/
theorem harm_pos {X : ℕ} (hX : 1 ≤ X) : 0 < harm X := by
  have h := log_succ_le_harm X
  have : 0 < Real.log ((X : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith)
  linarith

/-- Adding the last reciprocal gives the next harmonic sum (paper Lemma).
-/
theorem harm_succ (X : ℕ) : harm (X + 1) = harm X + 1 / ((X : ℝ) + 1) := by
  unfold harm
  rw [sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
  push_cast
  ring

/-- `harm (X + j) ≤ harm X + j`. -/
theorem harm_add_le (X j : ℕ) : harm (X + j) ≤ harm X + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, harm_succ]
    have h1 : 1 / ((↑(X + j) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ↑(X + j) := Nat.cast_nonneg _
      linarith
    push_cast at ih h1 ⊢
    linarith

/-- The logarithm of the natural-number index tends to infinity (paper Lemma).
-/
theorem tendsto_log_natCast_atTop : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `harm X / log X → 1`. -/
theorem tendsto_harm_div_log : Tendsto (fun X : ℕ => harm X / Real.log X) atTop (𝓝 1) := by
  have h1 : Tendsto (fun X : ℕ => 1 + 1 / Real.log X) atTop (𝓝 1) := by
    have hinv := tendsto_log_natCast_atTop.inv_tendsto_atTop
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa [one_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlog, one_mul]
    exact (Real.log_le_log (by linarith) (by linarith)).trans (log_succ_le_harm X)
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    rw [div_le_iff₀ hlog]
    calc harm X ≤ 1 + Real.log X := harm_le_one_add_log X
      _ = (1 + 1 / Real.log X) * Real.log X := by field_simp; ring

/-- `1/(k+1) ≤ log (k+1) - log k` for `k ≥ 1`. -/
theorem inv_succ_le_log_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < ((k : ℝ) + 1) / k := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  rw [Real.log_div (by positivity) hk'.ne', inv_div] at h
  have : 1 - (k : ℝ) / (k + 1) = 1 / (k + 1) := by field_simp; ring
  linarith

/-- `∑_{a < k < c} 1/(k+1) ≤ log c - log (a+1)`. -/
theorem sum_Ico_inv_succ_le_log (a : ℕ) :
    ∀ c, a + 1 ≤ c →
      ∑ k ∈ Ico (a + 1) c, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log c - Real.log ((a : ℝ) + 1) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [sum_Ico_succ_top hc]
    have h := inv_succ_le_log_sub (k := c) (by omega)
    push_cast
    linarith

/-- `1 + ∑_{0 < k < c} 1/(k+1) = harm c` for `c ≥ 1`. -/
theorem one_add_sum_Ico_eq_harm :
    ∀ c : ℕ, 1 ≤ c → 1 + ∑ k ∈ Ico 1 c, (1 : ℝ) / ((k : ℝ) + 1) = harm c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp [harm]
  | succ c hc ih =>
    rw [sum_Ico_succ_top hc, harm_succ, ← ih]
    ring

/-- **Summation by parts** (exact running form). -/
theorem abel_upper (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (δ : ℝ)
    (hS : ∀ N, 1 ≤ N → ∑ n ∈ Icc 1 N, f n ≤ δ * N) (a : ℕ) :
    ∀ c, a + 1 ≤ c → ∑ n ∈ Ioc a c, f n / n ≤
      (∑ n ∈ Ioc a c, f n) / c + δ * ∑ k ∈ Ico (a + 1) c, (1 : ℝ) / ((k : ℝ) + 1) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, sum_singleton, sum_singleton, Ico_self, sum_empty, mul_zero,
      add_zero]
  | succ c hc ih =>
    have hc1 : 1 ≤ c := by omega
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
    rw [sum_Ioc_succ_top (by omega : a ≤ c), sum_Ioc_succ_top (by omega : a ≤ c),
      sum_Ico_succ_top hc]
    set S' := ∑ n ∈ Ioc a c, f n with hS'
    have hS'le : S' ≤ δ * c := by
      refine le_trans ?_ (hS c hc1)
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hf n)
      rw [mem_Ioc] at hn
      rw [mem_Icc]
      omega
    have hstep : S' / c ≤ S' / ((c : ℝ) + 1) + δ / ((c : ℝ) + 1) := by
      rw [← add_div, div_le_div_iff₀ hcpos (by positivity)]
      nlinarith
    push_cast
    have hsplit : (S' + f (c + 1)) / ((c : ℝ) + 1) =
        S' / ((c : ℝ) + 1) + f (c + 1) / ((c : ℝ) + 1) := add_div _ _ _
    rw [hsplit, mul_add, mul_one_div]
    linarith

/-- **Summation by parts** (bound form). -/
theorem abel_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (δ : ℝ)
    (hS : ∀ N, 1 ≤ N → ∑ n ∈ Icc 1 N, f n ≤ δ * N) (a c : ℕ) (hac : a + 1 ≤ c) :
    ∑ n ∈ Ioc a c, f n / n ≤ δ * (1 + ∑ k ∈ Ico (a + 1) c, (1 : ℝ) / ((k : ℝ) + 1)) := by
  have h := abel_upper f hf δ hS a c hac
  have hc1 : 1 ≤ c := by omega
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hle : (∑ n ∈ Ioc a c, f n) / c ≤ δ := by
    rw [div_le_iff₀ hcpos]
    refine le_trans ?_ (hS c hc1)
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hf n)
    rw [mem_Ioc] at hn
    rw [mem_Icc]
    omega
  linarith

/-- Prefix form: `∑_{1 ≤ n ≤ X} f n / n ≤ δ · harm X`. -/
theorem abel_prefix (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (δ : ℝ)
    (hS : ∀ N, 1 ≤ N → ∑ n ∈ Icc 1 N, f n ≤ δ * N) (X : ℕ) :
    ∑ n ∈ Icc 1 X, f n / n ≤ δ * harm X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [harm_zero, mul_zero, Finset.Icc_eq_empty (by norm_num), sum_empty]
  have hIcc : Icc 1 X = Ioc 0 X := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have h := abel_bound f hf δ hS 0 X (by omega)
  rw [zero_add, one_add_sum_Ico_eq_harm X hX] at h
  rw [hIcc]
  exact h

end LambertDigits.Averages
