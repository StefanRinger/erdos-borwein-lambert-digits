import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite good-class Jensen reduction

The tangent-line inequality for `exp` proves the good-class lower bound
directly.  No conditional probability space, normalization of the retained
weights, or separate monotonicity argument in their total mass is required.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem exp_neg_tangent (a x : ℝ) :
    Real.exp (-a) * (1 + a - x) ≤ Real.exp (-x) := by
  calc
    Real.exp (-a) * (1 + a - x) = Real.exp (-a) * ((a - x) + 1) := by ring
    _ ≤ Real.exp (-a) * Real.exp (a - x) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - x)) (Real.exp_pos _).le
    _ = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem finite_jensen_lower {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (p A : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 0 < p) (hA : 0 ≤ A)
    (hmass : p ≤ ∑ i ∈ s, w i) (hmoment : (∑ i ∈ s, w i * x i) ≤ A) :
    p * Real.exp (-A / p) ≤ ∑ i ∈ s, w i * Real.exp (-x i) := by
  have heq : (1 + A / p) * p - A = p := by
    field_simp
    ring
  have hcoef : 0 ≤ 1 + A / p := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmass hcoef
  have hcore : p ≤ (1 + A / p) * (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i := by
    linarith
  have hsum :
      Real.exp (-(A / p)) *
          ((1 + A / p) * (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i) ≤
        ∑ i ∈ s, w i * Real.exp (-x i) := by
    calc
      _ = ∑ i ∈ s, (Real.exp (-(A / p)) * (1 + A / p) * w i -
          Real.exp (-(A / p)) * (w i * x i)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        ring
      _ = ∑ i ∈ s, w i * (Real.exp (-(A / p)) * (1 + A / p - x i)) := by
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (exp_neg_tangent (A / p) (x i)) (hw i hi)
  calc
    p * Real.exp (-A / p) = Real.exp (-(A / p)) * p := by rw [neg_div]; ring
    _ ≤ Real.exp (-(A / p)) *
        ((1 + A / p) * (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i) :=
      mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
    _ ≤ _ := hsum

theorem finite_jensen_capped_lower {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (p A C : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 0 < p) (hA : 0 ≤ A)
    (hmass : p ≤ ∑ i ∈ s, w i) (htotal : (∑ i ∈ s, w i) ≤ 1)
    (hmoment : (∑ i ∈ s, w i * x i) ≤ A) :
    p * Real.exp (-A / p) - Real.exp (-C) ≤
      ∑ i ∈ s.filter (fun i => x i ≤ C), w i * Real.exp (-x i) := by
  classical
  have htailmass : (∑ i ∈ s.filter (fun i => ¬x i ≤ C), w i) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ s, w i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i hi hnot
        exact hw i hi)
      _ ≤ 1 := htotal
  have htail :
      (∑ i ∈ s.filter (fun i => ¬x i ≤ C), w i * Real.exp (-x i)) ≤ Real.exp (-C) := by
    calc
      _ ≤ ∑ i ∈ s.filter (fun i => ¬x i ≤ C), w i * Real.exp (-C) := by
        apply sum_le_sum
        intro i hi
        rcases mem_filter.mp hi with ⟨hi, hx⟩
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        exact Real.exp_le_exp.mpr (by linarith)
      _ = (∑ i ∈ s.filter (fun i => ¬x i ≤ C), w i) * Real.exp (-C) := by rw [sum_mul]
      _ ≤ 1 * Real.exp (-C) := mul_le_mul_of_nonneg_right htailmass (Real.exp_pos _).le
      _ = _ := one_mul _
  have hj := finite_jensen_lower s w x p A hw hp hA hmass hmoment
  have hsplit := sum_filter_add_sum_filter_not s (fun i => x i ≤ C)
    (fun i => w i * Real.exp (-x i))
  linarith

end LambertDigits.Digits.Foundation.Resonant
