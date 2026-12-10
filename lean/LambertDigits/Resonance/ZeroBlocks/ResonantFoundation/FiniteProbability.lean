import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted probability inequalities

These statements expose their hypotheses directly and do not introduce a
global probability axiom or assume any sieve-derived moment estimate.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem finite_markov_power {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (q : ℕ) {T : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hT : 0 < T) :
    (∑ i ∈ s.filter (fun i => T ≤ x i), w i) ≤
      (∑ i ∈ s, w i * x i ^ q) / T ^ q := by
  classical
  apply (le_div_iff₀ (pow_pos hT q)).mpr
  calc
    (∑ i ∈ s.filter (fun i => T ≤ x i), w i) * T ^ q =
        ∑ i ∈ s.filter (fun i => T ≤ x i), w i * T ^ q := by rw [sum_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => T ≤ x i), w i * x i ^ q := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hT.le (mem_filter.mp hi).2 q) (hw i (mem_filter.mp hi).1)
    _ ≤ ∑ i ∈ s, w i * x i ^ q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i hi hnot
        exact mul_nonneg (hw i hi) (pow_nonneg (hx i hi) q))

theorem finite_second_moment_cauchy {ι : Type*} (s : Finset ι) (w Z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * Z i) ^ 2 ≤
      (∑ i ∈ s.filter (fun i => Z i ≠ 0), w i) *
        (∑ i ∈ s, w i * Z i ^ 2) := by
  classical
  have hf : ∀ i ∈ s, 0 ≤ (if Z i ≠ 0 then w i else 0) := by
    intro i hi
    split_ifs <;> first | exact hw i hi | exact le_rfl
  have hg : ∀ i ∈ s, 0 ≤ w i * Z i ^ 2 := by
    intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  have ht : ∀ i ∈ s, (w i * Z i) ^ 2 ≤
      (if Z i ≠ 0 then w i else 0) * (w i * Z i ^ 2) := by
    intro i hi
    by_cases hZ : Z i = 0
    · simp [hZ]
    · simp only [if_pos hZ]
      ring_nf
      exact le_rfl
  simpa only [sum_filter] using
    (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg ht)

theorem finite_second_moment_lower {ι : Type*} (s : Finset ι) (w Z : ι → ℝ)
    {M₁ M₂ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hfirst : M₁ ≤ ∑ i ∈ s, w i * Z i)
    (hsecond : (∑ i ∈ s, w i * Z i ^ 2) ≤ M₂) :
    M₁ ^ 2 / M₂ ≤ ∑ i ∈ s.filter (fun i => Z i ≠ 0), w i := by
  classical
  have hmass : 0 ≤ ∑ i ∈ s.filter (fun i => Z i ≠ 0), w i :=
    sum_nonneg (fun i hi => hw i (mem_filter.mp hi).1)
  apply (div_le_iff₀ hM₂).mpr
  calc
    M₁ ^ 2 ≤ (∑ i ∈ s, w i * Z i) ^ 2 := by nlinarith
    _ ≤ (∑ i ∈ s.filter (fun i => Z i ≠ 0), w i) *
        (∑ i ∈ s, w i * Z i ^ 2) := finite_second_moment_cauchy s w Z hw
    _ ≤ _ := mul_le_mul_of_nonneg_left hsecond hmass

theorem weighted_event_subtraction {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Prop) [DecidablePred A] [DecidablePred B]
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s.filter A, w i) - (∑ i ∈ s.filter B, w i) ≤
      ∑ i ∈ s.filter (fun i => A i ∧ ¬B i), w i := by
  classical
  have hsub : (s.filter A).filter B ⊆ s.filter B := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hiA, hiB⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hiA).1, hiB⟩
  have hbound : (∑ i ∈ (s.filter A).filter B, w i) ≤ ∑ i ∈ s.filter B, w i :=
    sum_le_sum_of_subset_of_nonneg hsub (by
      intro i hi hnot
      exact hw i (mem_filter.mp hi).1)
  have hsplit := sum_filter_add_sum_filter_not (s.filter A) B w
  simp only [filter_filter] at hsplit
  simp only [filter_filter] at hbound
  linarith

theorem weighted_union_bound {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (A : κ → ι → Prop) [∀ j, DecidablePred (A j)]
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s.filter (fun i => ∃ j ∈ t, A j i), w i) ≤
      ∑ j ∈ t, ∑ i ∈ s.filter (A j), w i := by
  classical
  simp only [sum_filter]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, if A j i then w i else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hA : ∃ j ∈ t, A j i
      · rw [if_pos hA]
        obtain ⟨j, hj, hji⟩ := hA
        have hsingle := single_le_sum (s := t) (f := fun j => if A j i then w i else 0)
          (fun j hj => by split_ifs <;> first | exact hw i hi | exact le_rfl) hj
        simpa only [if_pos hji] using hsingle
      · rw [if_neg hA]
        exact sum_nonneg (fun j hj => by split_ifs <;> first | exact hw i hi | exact le_rfl)
    _ = _ := sum_comm

end LambertDigits.Digits.Foundation.Resonant
