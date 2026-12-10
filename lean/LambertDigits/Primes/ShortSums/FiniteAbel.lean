import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Abel bounds for the growth bridge

Algebraic summation by parts is already available in Mathlib. The following
adapter obtains the norm bound with decreasing nonnegative weights
and without loss in the number of summands.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Positive form of the finite Abel identity, with partial sums starting at zero. -/
theorem sum_range_smul_abel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (z : ℕ → E) (N : ℕ) :
    ∑ i ∈ range (N + 1), w i • z i =
      w N • (∑ i ∈ range (N + 1), z i) +
        ∑ i ∈ range N, (w i - w (i + 1)) • (∑ j ∈ range (i + 1), z j) := by
  have h := Finset.sum_range_by_parts w z (N + 1)
  simpa only [Nat.add_sub_cancel, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← neg_smul, neg_add_rev, neg_neg] using h

/-- A uniform norm bound for the partial sums is preserved after
decreasing weighting, multiplied only by the first weight. -/
theorem norm_sum_range_smul_le_of_partial_sums
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℕ → ℝ) (z : ℕ → E) (N : ℕ) {A : ℝ}
    (hw : ∀ i ≤ N, 0 ≤ w i)
    (hmono : ∀ i < N, w (i + 1) ≤ w i)
    (hpartial : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → ‖∑ i ∈ range m, z i‖ ≤ A) :
    ‖∑ i ∈ range (N + 1), w i • z i‖ ≤ w 0 * A := by
  rw [sum_range_smul_abel]
  calc
    ‖w N • (∑ i ∈ range (N + 1), z i) +
        ∑ i ∈ range N, (w i - w (i + 1)) • (∑ j ∈ range (i + 1), z j)‖
      ≤ ‖w N • (∑ i ∈ range (N + 1), z i)‖ +
        ‖∑ i ∈ range N, (w i - w (i + 1)) • (∑ j ∈ range (i + 1), z j)‖ :=
          norm_add_le _ _
    _ ≤ w N * A + ∑ i ∈ range N, (w i - w (i + 1)) * A := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw N le_rfl)]
        exact mul_le_mul_of_nonneg_left (hpartial (N + 1) (by omega) le_rfl) (hw N le_rfl)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        have hiN := Finset.mem_range.mp hi
        have hwi : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hmono i hiN)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwi]
        exact mul_le_mul_of_nonneg_left
          (hpartial (i + 1) (by omega) (by omega)) hwi
    _ = w 0 * A := by
      rw [← Finset.sum_mul, Finset.sum_range_sub']
      ring

/-- Version for exactly `N` summands; for the empty sum, only
explicit nonnegativity of the bound is needed. -/
theorem norm_sum_range_smul_le_of_partial_sums'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℕ → ℝ) (z : ℕ → E) (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ i ≤ N, 0 ≤ w i)
    (hmono : ∀ i < N, w (i + 1) ≤ w i)
    (hpartial : ∀ m : ℕ, m ≤ N → ‖∑ i ∈ range m, z i‖ ≤ A) :
    ‖∑ i ∈ range N, w i • z i‖ ≤ w 0 * A := by
  cases N with
  | zero => simpa using mul_nonneg (hw 0 le_rfl) hA
  | succ N =>
      exact norm_sum_range_smul_le_of_partial_sums w z N
        (fun i hi => hw i (by omega)) (fun i hi => hmono i (by omega))
        (fun m _ hm => hpartial m hm)

/-- Shifted interval version, matching the short sums `(N,R]`. -/
theorem norm_sum_Ioc_smul_le_of_partial_sums
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℕ → ℝ) (z : ℕ → E) {N R : ℕ} (hNR : N ≤ R) {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ i ∈ Icc (N + 1) (R + 1), 0 ≤ w i)
    (hmono : ∀ i ∈ Ioc N R, w (i + 1) ≤ w i)
    (hpartial : ∀ r ∈ Icc N R, ‖∑ i ∈ Ioc N r, z i‖ ≤ A) :
    ‖∑ i ∈ Ioc N R, w i • z i‖ ≤ w (N + 1) * A := by
  have hrange (r : ℕ) (hr : N ≤ r) (f : ℕ → E) :
      (∑ i ∈ Ioc N r, f i) = ∑ i ∈ range (r - N), f (N + 1 + i) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
  rw [hrange R hNR]
  apply norm_sum_range_smul_le_of_partial_sums' (fun i => w (N + 1 + i))
    (fun i => z (N + 1 + i)) (R - N) hA
  · intro i hi
    exact hw _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro i hi
    have h := hmono (N + 1 + i) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    simpa only [Nat.add_assoc] using h
  · intro m hm
    have h := hpartial (N + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hrange (N + m) (by omega), Nat.add_sub_cancel_left] at h
    exact h

#print axioms sum_range_smul_abel
#print axioms norm_sum_range_smul_le_of_partial_sums
#print axioms norm_sum_Ioc_smul_le_of_partial_sums

end LambertDigits.Primes.ShortSums
