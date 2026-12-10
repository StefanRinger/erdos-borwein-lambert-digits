import LambertDigits.Digits.Foundation.BinaryObstruction.DigitBlocks
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The divisor series, Lambert identity, and bounded carry

This file connects the finite arithmetic digit-cost estimates to the actual
Erdős–Borwein series. Its analytic estimates use only geometric series and
the elementary bound `tau n ≤ n`.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

open Finset

noncomputable section

def coeffValue (B : ℕ) : ℝ := ∑' n : ℕ, (tau n : ℝ) / (B : ℝ) ^ n

def erdosBorwein (B : ℕ) : ℝ := ∑' n : ℕ+, 1 / ((B : ℝ) ^ (n : ℕ) - 1)

def coeffPrefix (B N : ℕ) : ℕ := ∑ n ∈ Ioc 0 N, tau n * B ^ (N - n)

def coeffTail (B N : ℕ) : ℝ :=
  ∑' k : ℕ, (tau (N + k + 1) : ℝ) / (B : ℝ) ^ (k + 1)

private lemma base_cast_pos {B : ℕ} (hB : 2 ≤ B) : (0 : ℝ) < B := by
  exact_mod_cast (by omega : 0 < B)

private lemma base_cast_gt_one {B : ℕ} (hB : 2 ≤ B) : (1 : ℝ) < B := by
  exact_mod_cast (by omega : 1 < B)

private lemma norm_inv_base_lt_one {B : ℕ} (hB : 2 ≤ B) :
    ‖(1 : ℝ) / (B : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_lt_one (base_cast_pos hB)).mpr (base_cast_gt_one hB)

private lemma summable_nat_div_pow {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (n : ℝ) / (B : ℝ) ^ n) := by
  simpa only [div_eq_mul_inv, one_mul, inv_pow] using
    (hasSum_coe_mul_geometric_of_norm_lt_one (norm_inv_base_lt_one hB)).summable

theorem summable_coeffTerms {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (tau n : ℝ) / (B : ℝ) ^ n) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) (summable_nat_div_pow hB)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_divisors_le_self n

theorem coeffValue_nonneg (B : ℕ) : 0 ≤ coeffValue B := by
  apply tsum_nonneg
  intro n
  positivity

theorem coeffTail_nonneg (B N : ℕ) : 0 ≤ coeffTail B N := by
  apply tsum_nonneg
  intro k
  positivity

private lemma tsum_nat_div_eight_pow :
    (∑' n : ℕ, (n : ℝ) / (8 : ℝ) ^ n) = (8 / 49 : ℝ) := by
  have hh := tsum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 8 : ℝ)) (by norm_num)
  have hh' := hh.trans
    (by norm_num : (1 / 8 : ℝ) / (1 - 1 / 8) ^ 2 = (8 / 49 : ℝ))
  simpa only [div_eq_mul_inv, one_mul, inv_pow] using hh'

theorem coeffValue_le_eight_div_forty_nine {B : ℕ} (hB : 8 ≤ B) :
    coeffValue B ≤ (8 / 49 : ℝ) := by
  have hB2 : 2 ≤ B := by omega
  calc
    coeffValue B ≤ ∑' n : ℕ, (n : ℝ) / (8 : ℝ) ^ n := by
      apply Summable.tsum_le_tsum (fun n => ?_)
        (summable_coeffTerms hB2) (summable_nat_div_pow (B := 8) (by decide))
      calc
        (tau n : ℝ) / (B : ℝ) ^ n ≤ (n : ℝ) / (B : ℝ) ^ n := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.card_divisors_le_self n
        _ ≤ (n : ℝ) / (8 : ℝ) ^ n := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hB) _
    _ = (8 / 49 : ℝ) := tsum_nat_div_eight_pow

theorem coeffValue_lt_one {B : ℕ} (hB : 8 ≤ B) : coeffValue B < 1 :=
  (coeffValue_le_eight_div_forty_nine hB).trans_lt (by norm_num)

theorem summable_erdosBorwein_terms {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => (1 : ℝ) / ((B : ℝ) ^ (n : ℕ) - 1)) := by
  have hs : Summable (fun n : ℕ+ => (1 / (B : ℝ)) ^ (n : ℕ) /
      (1 - (1 / (B : ℝ)) ^ (n : ℕ))) := by
    convert! (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) 0
      (norm_inv_base_lt_one hB)).comp_injective
        (i := fun n : ℕ+ => (n : ℕ)) PNat.coe_injective using 1
    ext n
    simp only [Function.comp_apply, pow_zero, one_mul]
  apply hs.congr
  intro n
  have hB0 : (B : ℝ) ≠ 0 := ne_of_gt (base_cast_pos hB)
  have hpow : (1 : ℝ) < (B : ℝ) ^ (n : ℕ) :=
    one_lt_pow₀ (base_cast_gt_one hB) (Nat.ne_of_gt n.pos)
  have hpow0 : (B : ℝ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hB0
  have hpow1 : (B : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
  simp only [one_div, inv_pow]
  field_simp

theorem coeffValue_eq_erdosBorwein {B : ℕ} (hB : 2 ≤ B) :
    coeffValue B = erdosBorwein B := by
  have hB0 : (B : ℝ) ≠ 0 := ne_of_gt (base_cast_pos hB)
  have hLam := tsum_pow_div_one_sub_eq_tsum_sigma
    (𝕜 := ℝ) (r := 1 / (B : ℝ)) (norm_inv_base_lt_one hB) 0
  calc
    coeffValue B = ∑' n : ℕ+, (tau (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ) := by
      symm
      unfold coeffValue
      exact tsum_pnat_eq_tsum_of_eq_zero
        (f := fun n : ℕ => (tau n : ℝ) / (B : ℝ) ^ n) (by simp [tau])
    _ = ∑' n : ℕ+, ((ArithmeticFunction.sigma 0) (n : ℕ) : ℝ) *
        (1 / (B : ℝ)) ^ (n : ℕ) := by
      apply tsum_congr
      intro n
      simp only [ArithmeticFunction.sigma_zero_apply, tau, div_eq_mul_inv, one_mul, inv_pow]
    _ = ∑' n : ℕ+, (1 / (B : ℝ)) ^ (n : ℕ) /
        (1 - (1 / (B : ℝ)) ^ (n : ℕ)) := by
      simpa only [pow_zero, one_mul] using hLam.symm
    _ = erdosBorwein B := by
      apply tsum_congr
      intro n
      have hpow : (1 : ℝ) < (B : ℝ) ^ (n : ℕ) :=
        one_lt_pow₀ (base_cast_gt_one hB) (Nat.ne_of_gt n.pos)
      have hpow0 : (B : ℝ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hB0
      have hpow1 : (B : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
      simp only [one_div, inv_pow]
      field_simp

private lemma sum_Ioc_zero_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (hf0 : f 0 = 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) = ∑ n ∈ range (N + 1), f n := by
  apply Finset.sum_subset
  · intro n hn
    have hh := Finset.mem_Ioc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn hni
    have hnN := Finset.mem_range.mp hn
    have hn0 : n = 0 := by
      simp only [Finset.mem_Ioc] at hni
      omega
    simpa only [hn0] using hf0

private lemma scale_div_pow_le {b : ℝ} (hb : b ≠ 0) (N n : ℕ)
    (hn : n ≤ N) (x : ℝ) : b ^ N * (x / b ^ n) = x * b ^ (N - n) := by
  have hpow : b ^ N = b ^ (N - n) * b ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

private lemma scale_div_pow_add {b : ℝ} (hb : b ≠ 0) (N k : ℕ) (x : ℝ) :
    b ^ N * (x / b ^ (N + k)) = x / b ^ k := by
  rw [pow_add]
  field_simp

theorem summable_coeffTail_terms {B : ℕ} (hB : 2 ≤ B) (N : ℕ) :
    Summable (fun k : ℕ => (tau (N + k + 1) : ℝ) / (B : ℝ) ^ (k + 1)) := by
  have hs := (summable_nat_add_iff (N + 1)).mpr (summable_coeffTerms hB)
  have hm := hs.mul_left ((B : ℝ) ^ N)
  apply hm.congr
  intro k
  rw [show k + (N + 1) = N + (k + 1) by omega]
  simpa only [Nat.add_assoc] using
    scale_div_pow_add (ne_of_gt (base_cast_pos hB)) N (k + 1)
      (tau (N + (k + 1)) : ℝ)

theorem scaled_coeffValue_eq_prefix_add_tail {B : ℕ} (hB : 2 ≤ B) (N : ℕ) :
    (B : ℝ) ^ N * coeffValue B = (coeffPrefix B N : ℝ) + coeffTail B N := by
  have hB0 : (B : ℝ) ≠ 0 := ne_of_gt (base_cast_pos hB)
  have hs := summable_coeffTerms hB
  have hsum : coeffValue B =
      (∑ n ∈ range (N + 1), (tau n : ℝ) / (B : ℝ) ^ n) +
        ∑' k : ℕ, (tau (k + (N + 1)) : ℝ) / (B : ℝ) ^ (k + (N + 1)) :=
    (hs.sum_add_tsum_nat_add (N + 1)).symm
  rw [hsum, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    calc
      (∑ n ∈ range (N + 1), (B : ℝ) ^ N * ((tau n : ℝ) / (B : ℝ) ^ n)) =
          ∑ n ∈ range (N + 1), (tau n : ℝ) * (B : ℝ) ^ (N - n) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact scale_div_pow_le hB0 N n (by have hh := Finset.mem_range.mp hn; omega) _
      _ = ∑ n ∈ Ioc 0 N, (tau n : ℝ) * (B : ℝ) ^ (N - n) :=
        (sum_Ioc_zero_eq_range _ (by simp [tau]) N).symm
      _ = (coeffPrefix B N : ℝ) := by
        simp only [coeffPrefix, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  · rw [← tsum_mul_left]
    unfold coeffTail
    apply tsum_congr
    intro k
    rw [show k + (N + 1) = N + (k + 1) by omega]
    simpa only [Nat.add_assoc] using
      scale_div_pow_add hB0 N (k + 1) (tau (N + (k + 1)) : ℝ)

private lemma hasSum_inv_eight_succ :
    HasSum (fun k : ℕ => (1 : ℝ) / (8 : ℝ) ^ (k + 1)) (1 / 7 : ℝ) := by
  have hh := hasSum_geometric_of_norm_lt_one (ξ := (1 / 8 : ℝ)) (by norm_num)
  have hs := (hasSum_nat_add_iff' 1).mpr hh
  convert! hs using 1
  · ext k
    simp only [div_eq_mul_inv, one_mul, inv_pow]
  · norm_num

private lemma hasSum_succ_div_eight_pow :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (8 : ℝ) ^ (k + 1))
      (8 / 49 : ℝ) := by
  have hh := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 8 : ℝ)) (by norm_num)
  have hs := (hasSum_nat_add_iff' 1).mpr hh
  convert! hs using 1
  · ext k
    simp only [div_eq_mul_inv, one_mul, inv_pow]
  · norm_num

private lemma hasSum_linear_eight_succ (N : ℕ) :
    HasSum (fun k : ℕ => ((N + k + 1 : ℕ) : ℝ) / (8 : ℝ) ^ (k + 1))
      ((N : ℝ) / 7 + 8 / 49) := by
  have hh := (hasSum_inv_eight_succ.mul_left (N : ℝ)).add hasSum_succ_div_eight_pow
  convert! hh using 1
  · ext k
    push_cast
    ring
  · ring

theorem coeffTail_le_linear {B : ℕ} (hB : 8 ≤ B) (N : ℕ) :
    coeffTail B N ≤ (N : ℝ) / 7 + 8 / 49 := by
  have hB2 : 2 ≤ B := by omega
  apply hasSum_le (fun k => ?_) (summable_coeffTail_terms hB2 N).hasSum
    (hasSum_linear_eight_succ N)
  calc
    (tau (N + k + 1) : ℝ) / (B : ℝ) ^ (k + 1) ≤
        ((N + k + 1 : ℕ) : ℝ) / (B : ℝ) ^ (k + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.card_divisors_le_self (N + k + 1)
    _ ≤ ((N + k + 1 : ℕ) : ℝ) / (8 : ℝ) ^ (k + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hB) _

theorem coeffTail_le_N {B N : ℕ} (hB : 8 ≤ B) (hN : 1 ≤ N) :
    coeffTail B N ≤ (N : ℝ) := by
  have hh := coeffTail_le_linear hB N
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem floor_scaled_coeffValue_eq {B : ℕ} (hB : 2 ≤ B) (N : ℕ) :
    ⌊(B : ℝ) ^ N * coeffValue B⌋₊ = coeffPrefix B N + ⌊coeffTail B N⌋₊ := by
  rw [scaled_coeffValue_eq_prefix_add_tail hB N,
    add_comm (coeffPrefix B N : ℝ) (coeffTail B N),
    Nat.floor_add_natCast (coeffTail_nonneg B N)]
  exact Nat.add_comm _ _

theorem bitSum_coeffPrefix_pow_two (t N : ℕ) :
    bitSum (coeffPrefix (2 ^ t) N) ≤ ∑ n ∈ Ioc 0 N, bitSum (tau n) := by
  unfold coeffPrefix
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, bitSum (tau n * (2 ^ t) ^ (N - n)) := bitSum_sum_le _ _
    _ = ∑ n ∈ Ioc 0 N, bitSum (tau n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← pow_mul, Nat.mul_comm (tau n), bitSum_two_pow_mul]

/-- The finite arithmetic cost controls the actual expansion, including its carry. -/
theorem bitSum_scaled_floor_le {t N : ℕ} (ht : 3 ≤ t) (hN : 1 ≤ N) :
    bitSum ⌊((2 ^ t : ℕ) : ℝ) ^ N * coeffValue (2 ^ t)⌋₊ ≤
      (∑ n ∈ Ioc 0 N, bitSum (tau n)) + Nat.log 2 N + 1 := by
  have hB8 : 8 ≤ 2 ^ t := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hB2 : 2 ≤ 2 ^ t := by omega
  rw [floor_scaled_coeffValue_eq hB2 N]
  calc
    _ ≤ bitSum (coeffPrefix (2 ^ t) N) + bitSum ⌊coeffTail (2 ^ t) N⌋₊ :=
      bitSum_add_le _ _
    _ ≤ (∑ n ∈ Ioc 0 N, bitSum (tau n)) + (Nat.log 2 N + 1) :=
      Nat.add_le_add (bitSum_coeffPrefix_pow_two t N)
        (bitSum_le_log_of_le (Nat.floor_le_of_le (coeffTail_le_N hB8 hN)))
    _ = (∑ n ∈ Ioc 0 N, bitSum (tau n)) + Nat.log 2 N + 1 := by omega

end

end LambertDigits.Digits.Foundation.BinaryObstruction
