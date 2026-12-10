import LambertDigits.Digits.Foundation.BinaryObstruction.Bits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A finite mean bound for the binary cost of the 2-adic valuation

The eleven exact valuation fibres give the constant `2439 / 2048`.
After extracting a factor `2048`, Legendre's inequality bounds the remaining
valuation sum by the length of the interval.  This contributes `13 / 2048`.
The entire assertion is finite; it uses no prime-distribution theorem.
-/

open Finset

namespace LambertDigits.Digits.Foundation.BinaryObstruction

def valuationFiber (M v : ℕ) : Finset ℕ :=
  (Ioc 0 M).filter fun n => n.factorization 2 = v

theorem valuationFiber_eq_sdiff (M v : ℕ) :
    valuationFiber M v =
      (Ioc 0 M).filter (fun n => 2 ^ v ∣ n) \
        (Ioc 0 M).filter (fun n => 2 ^ (v + 1) ∣ n) := by
  ext n
  by_cases hn : n ∈ Ioc 0 M
  · have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Ioc.mp hn).1
    simp only [valuationFiber, mem_filter, mem_sdiff, hn, true_and,
      Nat.prime_two.pow_dvd_iff_le_factorization hn0]
    omega
  · simp [valuationFiber, hn]

theorem valuationFiber_card (M v : ℕ) :
    (valuationFiber M v).card = M / 2 ^ v - M / 2 ^ (v + 1) := by
  rw [valuationFiber_eq_sdiff, card_sdiff_of_subset]
  · rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn, hd⟩
    exact mem_filter.mpr ⟨hn, dvd_trans (by simp [pow_succ]) hd⟩

theorem valuationFiber_card_le (M v : ℕ) :
    (valuationFiber M v).card ≤ M / 2 ^ (v + 1) + 1 := by
  have half_bound (q : ℕ) : q - q / 2 ≤ q / 2 + 1 := by omega
  simpa only [valuationFiber_card, pow_succ, Nat.div_div_eq_div_mul] using
    half_bound (M / 2 ^ v)

theorem valuationFiber_card_le_real (M v : ℕ) :
    ((valuationFiber M v).card : ℝ) ≤ (M : ℝ) / 2 ^ (v + 1) + 1 := by
  have hc : ((valuationFiber M v).card : ℝ) ≤ (M / 2 ^ (v + 1) : ℕ) + 1 := by
    exact_mod_cast valuationFiber_card_le M v
  have hd : ((M / 2 ^ (v + 1) : ℕ) : ℝ) ≤ (M : ℝ) / 2 ^ (v + 1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := M) (n := 2 ^ (v + 1)))
  linarith

theorem sum_factorization_eq (M p : ℕ) :
    (∑ n ∈ Ioc 0 M, n.factorization p) = M.factorial.factorization p := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le M), ih, Nat.factorial_succ,
        Nat.factorization_mul (Nat.succ_ne_zero M) (Nat.factorial_ne_zero M)]
      simp only [Finsupp.add_apply, Nat.succ_eq_add_one]
      omega

theorem sum_factorization_two_eq (M : ℕ) :
    (∑ n ∈ Ioc 0 M, n.factorization 2) = M.factorial.factorization 2 :=
  sum_factorization_eq M 2

theorem sum_factorization_le_div_pred (M : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ n ∈ Ioc 0 M, n.factorization p) ≤ M / (p - 1) := by
  rw [sum_factorization_eq]
  exact Nat.factorization_factorial_le_div_pred hp M

theorem sum_factorization_two_le (M : ℕ) :
    (∑ n ∈ Ioc 0 M, n.factorization 2) ≤ M := by
  simpa using sum_factorization_le_div_pred M Nat.prime_two

theorem sum_h_le_two_mul (M : ℕ) :
    (∑ n ∈ Ioc 0 M, h n) ≤ 2 * M := by
  calc
    (∑ n ∈ Ioc 0 M, h n) ≤ ∑ n ∈ Ioc 0 M, (n.factorization 2 + 1) := by
      apply sum_le_sum
      intro n hn
      exact bitSum_le _
    _ = (∑ n ∈ Ioc 0 M, n.factorization 2) + M := by
      simp [sum_add_distrib]
    _ ≤ 2 * M := by
      have hv := sum_factorization_two_le M
      omega

theorem sum_multiples_Ioc (M d : ℕ) (hd : 0 < d) (f : ℕ → ℕ) :
    (∑ n ∈ (Ioc 0 M).filter (fun n => d ∣ n), f n) =
      ∑ k ∈ Ioc 0 (M / d), f (d * k) := by
  symm
  refine sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases mem_Ioc.mp hk with ⟨hk0, hkM⟩
    apply mem_filter.mpr
    constructor
    · exact mem_Ioc.mpr ⟨Nat.mul_pos hd hk0,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkM⟩
    · exact dvd_mul_right d k
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn, hdn⟩
    rcases mem_Ioc.mp hn with ⟨hn0, hnM⟩
    refine ⟨n / d, mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hnM⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn0 hdn) hd
    · exact Nat.mul_div_cancel' hdn
  · intro k hk
    rfl

theorem h_mul_2048_le {k : ℕ} (hk : k ≠ 0) :
    h (2048 * k) ≤ 12 + k.factorization 2 := by
  have hfac : (2048 : ℕ).factorization 2 = 11 := by
    change (2 ^ 11 : ℕ).factorization 2 = 11
    exact Nat.factorization_pow_self Nat.prime_two
  unfold h
  rw [Nat.factorization_mul (by norm_num : (2048 : ℕ) ≠ 0) hk,
    Finsupp.add_apply, hfac]
  exact (bitSum_le _).trans (by omega)

theorem sum_h_large_valuation_le (M : ℕ) :
    (∑ n ∈ (Ioc 0 M).filter (fun n => 11 ≤ n.factorization 2), h n) ≤
      13 * (M / 2048) := by
  have hfilter : (Ioc 0 M).filter (fun n => 11 ≤ n.factorization 2) =
      (Ioc 0 M).filter (fun n => 2048 ∣ n) := by
    apply filter_congr
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Ioc.mp hn).1
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k := 11) hn0).symm
  rw [hfilter, sum_multiples_Ioc M 2048 (by norm_num)]
  calc
    (∑ k ∈ Ioc 0 (M / 2048), h (2048 * k)) ≤
        ∑ k ∈ Ioc 0 (M / 2048), (12 + k.factorization 2) := by
      apply sum_le_sum
      intro k hk
      exact h_mul_2048_le (Nat.ne_of_gt (mem_Ioc.mp hk).1)
    _ = 12 * (M / 2048) + ∑ k ∈ Ioc 0 (M / 2048), k.factorization 2 := by
      simp [sum_add_distrib, Nat.mul_comm]
    _ ≤ 13 * (M / 2048) := by
      have hv := sum_factorization_two_le (M / 2048)
      omega

theorem sum_h_small_valuation_eq (M : ℕ) :
    (∑ n ∈ (Ioc 0 M).filter (fun n => n.factorization 2 < 11), (h n : ℝ)) =
      ∑ v ∈ range 11, (bitSum (v + 1) : ℝ) * (valuationFiber M v).card := by
  have hf := sum_fiberwise_eq_sum_filter' (Ioc 0 M) (range 11)
    (fun n => n.factorization 2) (fun v => (bitSum (v + 1) : ℝ))
  simpa only [mem_range, h, sum_const, nsmul_eq_mul, valuationFiber,
    mul_comm] using hf.symm

theorem small_valuation_majorant (M : ℕ) :
    (∑ v ∈ range 11, (bitSum (v + 1) : ℝ) *
      ((M : ℝ) / 2 ^ (v + 1) + 1)) = (2439 / 2048 : ℝ) * M + 20 := by
  have h1 : bitSum 1 = 1 := by decide
  have h2 : bitSum 2 = 1 := by decide
  have h3 : bitSum 3 = 2 := by decide
  have h4 : bitSum 4 = 1 := by decide
  have h5 : bitSum 5 = 2 := by decide
  have h6 : bitSum 6 = 2 := by decide
  have h7 : bitSum 7 = 3 := by decide
  have h8 : bitSum 8 = 1 := by decide
  have h9 : bitSum 9 = 2 := by decide
  have h10 : bitSum 10 = 2 := by decide
  have h11 : bitSum 11 = 3 := by decide
  norm_num [sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

theorem sum_h_small_valuation_le (M : ℕ) :
    (∑ n ∈ (Ioc 0 M).filter (fun n => n.factorization 2 < 11), (h n : ℝ)) ≤
      (2439 / 2048 : ℝ) * M + 20 := by
  rw [sum_h_small_valuation_eq, ← small_valuation_majorant]
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (valuationFiber_card_le_real M v) (Nat.cast_nonneg _)

theorem sum_h_le (M : ℕ) :
    (∑ n ∈ Ioc 0 M, (h n : ℝ)) ≤ (613 / 512 : ℝ) * M + 20 := by
  have hs := sum_h_small_valuation_le M
  have ht :
      (∑ n ∈ (Ioc 0 M).filter (fun n => 11 ≤ n.factorization 2), (h n : ℝ)) ≤
        (13 : ℝ) * (M / 2048 : ℕ) := by
    exact_mod_cast sum_h_large_valuation_le M
  have hd : ((M / 2048 : ℕ) : ℝ) ≤ (M : ℝ) / 2048 := by
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := M) (n := 2048))
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 M)
    (fun n => n.factorization 2 < 11) (fun n => (h n : ℝ))
  simp only [not_lt] at hsplit
  linarith

end LambertDigits.Digits.Foundation.BinaryObstruction
