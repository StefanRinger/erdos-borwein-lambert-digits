import LambertDigits.Digits.Foundation.BinaryObstruction.DigitBlocks
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical digit frequencies and binary prefix costs

`IsNormal` is the ordinary frequency definition for every finite canonical
word.  The words use the floor/fract convention.  This module proves its implication to simple normality
and then to the mean binary cost of the actual real-number prefixes.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.BinaryObstruction

noncomputable def digitAt (B : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(B : ℝ) * Int.fract ((B : ℝ) ^ n * x)⌋₊

noncomputable def wordAt (B r : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(B : ℝ) ^ r * Int.fract ((B : ℝ) ^ n * x)⌋₊

noncomputable def radixPrefix (B : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(B : ℝ) ^ n * x⌋₊

def IsSimplyNormal (B : ℕ) (x : ℝ) : Prop :=
  ∀ d : ℕ, d < B →
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => digitAt B x n = d)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (B : ℝ)))

def IsNormal (B : ℕ) (x : ℝ) : Prop :=
  ∀ r d : ℕ, d < B ^ r →
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => wordAt B r x n = d)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (B : ℝ) ^ r))

theorem IsNormal.isSimplyNormal {B : ℕ} {x : ℝ} (hx : IsNormal B x) :
    IsSimplyNormal B x := by
  intro d hd
  have hw : wordAt B 1 x = digitAt B x := by
    funext n
    simp [wordAt, digitAt]
  simpa only [hw, pow_one] using hx 1 d (by simpa using hd)

theorem digitAt_lt {B : ℕ} (hB : 0 < B) (x : ℝ) (n : ℕ) :
    digitAt B x n < B := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  unfold digitAt
  rw [Nat.floor_lt (mul_nonneg hb.le (Int.fract_nonneg _))]
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((B : ℝ) ^ n * x)) hb

theorem prefix_zero {B : ℕ} {x : ℝ} (hx : x < 1) : radixPrefix B x 0 = 0 := by
  simpa [radixPrefix] using Nat.floor_eq_zero.mpr hx

theorem prefix_succ (B : ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    radixPrefix B x (n + 1) = B * radixPrefix B x n + digitAt B x n := by
  have hy : 0 ≤ (B : ℝ) ^ n * x := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx
  have hf : 0 ≤ (B : ℝ) * Int.fract ((B : ℝ) ^ n * x) :=
    mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  have key : (B : ℝ) ^ (n + 1) * x =
      (B : ℝ) * Int.fract ((B : ℝ) ^ n * x) + ((B * radixPrefix B x n : ℕ) : ℝ) := by
    simp only [radixPrefix, Nat.cast_mul]
    rw [natCast_floor_eq_intCast_floor hy]
    unfold Int.fract
    rw [pow_succ]
    ring
  unfold radixPrefix
  rw [key, Nat.floor_add_natCast hf]
  simp [radixPrefix, digitAt, Nat.add_comm]

theorem bitSum_prefix_eq_sum (t : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (N : ℕ) :
    bitSum (radixPrefix (2 ^ t) x N) =
      ∑ n ∈ Finset.range N, bitSum (digitAt (2 ^ t) x n) := by
  induction N with
  | zero => simp [prefix_zero hx1]
  | succ N ih =>
      rw [prefix_succ _ hx0]
      rw [Nat.add_comm (2 ^ t * radixPrefix (2 ^ t) x N)]
      rw [bitSum_append t _ _ (digitAt_lt (pow_pos (by decide) t) x N)]
      rw [ih, Finset.sum_range_succ]
      omega

theorem digit_cost_eq_weighted_counts {B : ℕ} (hB : 0 < B) (x : ℝ)
    (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (digitAt B x n)) =
      ∑ d ∈ Finset.range B, f d *
        (((Finset.range N).filter (fun n => digitAt B x n = d)).card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ Finset.range N, ∑ d ∈ Finset.range B,
        if digitAt B x n = d then f d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_eq_single (digitAt B x n)]
      · simp
      · intro d hd hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (digitAt_lt hB x n)))
    _ = ∑ d ∈ Finset.range B, ∑ n ∈ Finset.range N,
        if digitAt B x n = d then f d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      simp [mul_comm]

theorem IsSimplyNormal.tendsto_digit_cost {B : ℕ} {x : ℝ}
    (hB : 0 < B) (hx : IsSimplyNormal B x) (f : ℕ → ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (digitAt B x n)) / (N : ℝ))
      atTop (𝓝 ((∑ d ∈ Finset.range B, f d) / (B : ℝ))) := by
  have hs := tendsto_finsetSum (Finset.range B) (fun d hd =>
    (hx d (Finset.mem_range.mp hd)).const_mul (f d))
  convert hs using 1
  · funext N
    rw [digit_cost_eq_weighted_counts hB]
    simp only [Finset.sum_div, mul_div_assoc]
  · simp only [mul_one_div, Finset.sum_div]

theorem IsSimplyNormal.tendsto_bitSum_prefix {t : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hx : IsSimplyNormal (2 ^ t) x) :
    Tendsto (fun N : ℕ => (bitSum (radixPrefix (2 ^ t) x N) : ℝ) / (N : ℝ))
      atTop (𝓝 ((t : ℝ) / 2)) := by
  have hs := hx.tendsto_digit_cost (pow_pos (by decide) t) (fun d => (bitSum d : ℝ))
  have hc : (2 : ℝ) * (∑ d ∈ Finset.range (2 ^ t), (bitSum d : ℝ)) =
      (t : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sum_bitSum_range_pow_two t
  have hb : (((2 ^ t : ℕ) : ℝ)) ≠ 0 := by positivity
  have hmean : (∑ d ∈ Finset.range (2 ^ t), (bitSum d : ℝ)) /
      (((2 ^ t : ℕ) : ℝ)) = (t : ℝ) / 2 := by
    apply (div_eq_div_iff hb (by norm_num : (2 : ℝ) ≠ 0)).2
    nlinarith
  rw [hmean] at hs
  convert hs using 1
  funext N
  rw [bitSum_prefix_eq_sum t hx0 hx1, Nat.cast_sum]

theorem radixPrefix_pow (t N : ℕ) (x : ℝ) :
    radixPrefix (2 ^ t) x N = radixPrefix 2 x (t * N) := by
  simp only [radixPrefix, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

/-- Simple binary normality also determines costs along every fixed
power-base prefix subsequence; no equivalence of normal bases is assumed. -/
theorem IsSimplyNormal.tendsto_bitSum_prefix_of_binary {t : ℕ} {x : ℝ}
    (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x < 1) (hx : IsSimplyNormal 2 x) :
    Tendsto (fun N : ℕ => (bitSum (radixPrefix (2 ^ t) x N) : ℝ) / (N : ℝ))
      atTop (𝓝 ((t : ℝ) / 2)) := by
  have hbin : Tendsto (fun N : ℕ => (bitSum (radixPrefix 2 x N) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hx' : IsSimplyNormal (2 ^ 1) x := by simpa using hx
    simpa using hx'.tendsto_bitSum_prefix hx0 hx1
  have hm : Tendsto (fun N : ℕ => t * N) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with N hN
    calc
      a ≤ N := hN
      _ = 1 * N := by simp
      _ ≤ t * N := Nat.mul_le_mul_right N ht
  have hs := (hbin.comp hm).mul_const (t : ℝ)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hs using 1
  · funext N
    simp only [Function.comp_apply, radixPrefix_pow, Nat.cast_mul]
    by_cases hN : N = 0
    · simp [hN]
    · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      field_simp
  · congr 1
    ring

end LambertDigits.Digits.Foundation.BinaryObstruction
