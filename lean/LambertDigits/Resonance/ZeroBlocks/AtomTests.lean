import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative errors for rare, weighted core tests

This is the finite summation step in `lem:zero:laws`. The relative part is
weighted by the actual model test mass throughout. Replacing it by an
unweighted total-variation bound would lose the exponentially small event.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- Summing relative atom errors preserves the weighted model mass. -/
theorem weighted_relative_atom_comparison {ι : Type*}
    (s : Finset ι) (a b F : ι → ℝ) (ε R : ℝ)
    (hF : ∀ i ∈ s, 0 ≤ F i ∧ F i ≤ 1) (hR : 0 ≤ R)
    (hraw : ∀ i ∈ s, |a i - b i| ≤ ε * b i + R) :
    |(∑ i ∈ s, F i * a i) - ∑ i ∈ s, F i * b i| ≤
      ε * (∑ i ∈ s, F i * b i) + (s.card : ℝ) * R := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |F i * a i - F i * b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (ε * (F i * b i) + R) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (hF i hi).1]
      have hfirst := mul_le_mul_of_nonneg_left (hraw i hi) (hF i hi).1
      have hlast := mul_le_mul_of_nonneg_right (hF i hi).2 hR
      nlinarith
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

/-- A subsequent absolute coupling error adds `(1+ε)TV`; the preceding
relative error is still relative to the final model expectation. -/
theorem relative_comparison_after_absolute_transfer {A C B ε R T : ℝ}
    (hε : 0 ≤ ε) (hrel : |A - C| ≤ ε * C + R)
    (habs : |C - B| ≤ T) :
    |A - B| ≤ ε * B + (1 + ε) * T + R := by
  have htriangle := abs_sub_le A C B
  have hCB := (abs_le.mp habs).2
  have hmul := mul_le_mul_of_nonneg_left hCB hε
  nlinarith

/-- Exact finite form of the two-stage comparison in the paper:
arithmetic atoms to independent residues, then to independent Bernoulli sites. -/
theorem rare_core_test_comparison {ι : Type*}
    (s : Finset ι) (actual residue bernoulli F : ι → ℝ) (ε R T : ℝ)
    (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hF : ∀ i ∈ s, 0 ≤ F i ∧ F i ≤ 1)
    (hraw : ∀ i ∈ s, |actual i - residue i| ≤ ε * residue i + R)
    (hcoupling : |(∑ i ∈ s, F i * residue i) - ∑ i ∈ s, F i * bernoulli i| ≤ T) :
    |(∑ i ∈ s, F i * actual i) - ∑ i ∈ s, F i * bernoulli i| ≤
      ε * (∑ i ∈ s, F i * bernoulli i) + (1 + ε) * T + (s.card : ℝ) * R := by
  exact relative_comparison_after_absolute_transfer hε
    (weighted_relative_atom_comparison s actual residue F ε R hF hR hraw) hcoupling

/-- The explicit collision allowance in `lem:zero:laws`. -/
theorem core_collision_allowance {m k : ℕ} (hm : m ≤ 2 * k)
    {ε w : ℝ} (hε : ε ≤ 1) (hw : 0 < w) :
    (1 + ε) * ((m : ℝ) ^ 2 / w) ≤ 8 * (k : ℝ) ^ 2 / w := by
  have hm' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : (m : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  have hmul := mul_le_mul_of_nonneg_right (show 1 + ε ≤ (2 : ℝ) by linarith)
    (sq_nonneg (m : ℝ))
  nlinarith

#print axioms rare_core_test_comparison

end LambertDigits.Resonance.ZeroBlocks
