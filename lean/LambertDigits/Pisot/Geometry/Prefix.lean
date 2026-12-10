import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Removing a finite prefix in an integer base

The normality predicate here is exactly `LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal`.
Multiplying by a power of the base shifts its word observations by finitely
many positions.  The Cesàro adapter below needs no boundedness hypothesis.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- A finite shift preserves convergence of Cesàro averages. -/
theorem tendsto_cesaro_shift_iff (a : ℕ → ℝ) (k : ℕ) (L : ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, a (n + k)) / (N : ℝ))
        atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℝ))
        atTop (𝓝 L) := by
  have hsum (N : ℕ) :
      (∑ n ∈ range (N + k), a n) =
        (∑ n ∈ range k, a n) + ∑ n ∈ range N, a (n + k) := by
    simpa only [Nat.add_comm] using sum_range_add a k N
  have hpref := tendsto_const_div_atTop_nhds_zero_nat (∑ n ∈ range k, a n)
  have hden : Tendsto (fun N : ℕ => 1 + (k : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  constructor
  · intro h
    apply (tendsto_add_atTop_iff_nat k).1
    have hratio : Tendsto
        (fun N : ℕ => (N : ℝ) / ((N + k : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (k : ℝ)
    have hprefshift := (tendsto_add_atTop_iff_nat k).2 hpref
    have hlim : Tendsto
        (fun N : ℕ =>
          ((∑ n ∈ range N, a (n + k)) / (N : ℝ)) *
            ((N : ℝ) / ((N + k : ℕ) : ℝ)) +
              (∑ n ∈ range k, a n) / ((N + k : ℕ) : ℝ)) atTop (𝓝 L) := by
      simpa only [mul_one, add_zero] using (h.mul hratio).add hprefshift
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hNkpos : (0 : ℝ) < (N : ℝ) + k := by positivity
    simp only [hsum, Nat.cast_add]
    field_simp [ne_of_gt hNpos, ne_of_gt hNkpos]
    <;> ring
  · intro h
    have hs := (tendsto_add_atTop_iff_nat k).2 h
    have hlim : Tendsto
        (fun N : ℕ =>
          ((∑ n ∈ range (N + k), a n) / ((N + k : ℕ) : ℝ)) *
            (1 + (k : ℝ) / (N : ℝ)) -
              (∑ n ∈ range k, a n) / (N : ℝ)) atTop (𝓝 L) := by
      simpa only [mul_one, sub_zero] using (hs.mul hden).sub hpref
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hNkpos : (0 : ℝ) < (N : ℝ) + k := by positivity
    simp only [hsum, Nat.cast_add]
    field_simp [ne_of_gt hNpos, ne_of_gt hNkpos]
    <;> ring

/-- Multiplication by `B ^ k` shifts every block observation by `k`. -/
theorem wordAt_mul_pow (B r k : ℕ) (x : ℝ) (n : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r ((B : ℝ) ^ k * x) n =
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x (n + k) := by
  simp only [LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, pow_add, mul_assoc]

/-- Multiplication by a power of the integer base preserves normality. -/
theorem isNormal_mul_pow_iff (B k : ℕ) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((B : ℝ) ^ k * x) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  classical
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal
  simp only [wordAt_mul_pow, Finset.natCast_card_filter]
  constructor <;> intro h r d hd
  · exact (tendsto_cesaro_shift_iff
      (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n = d then 1 else 0)
      k (1 / (B : ℝ) ^ r)).1 (h r d hd)
  · exact (tendsto_cesaro_shift_iff
      (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n = d then 1 else 0)
      k (1 / (B : ℝ) ^ r)).2 (h r d hd)

/-- Division by a power of a positive integer base preserves normality. -/
theorem isNormal_div_pow_iff {B : ℕ} (hB : 0 < B) (k : ℕ) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (x / (B : ℝ) ^ k) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hpow : (B : ℝ) ^ k ≠ 0 := pow_ne_zero k hB0
  have heq : (B : ℝ) ^ k * (x / (B : ℝ) ^ k) = x := by
    field_simp [hpow]
  simpa only [heq] using (isNormal_mul_pow_iff B k (x / (B : ℝ) ^ k)).symm

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.tendsto_cesaro_shift_iff
#print axioms LambertDigits.Pisot.Geometry.isNormal_mul_pow_iff
#print axioms LambertDigits.Pisot.Geometry.isNormal_div_pow_iff
