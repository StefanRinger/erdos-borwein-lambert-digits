import LambertDigits.Probability.PermutationSource
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The permutation-source entropy budget: a finite bound and limit

The asymptotic statement follows elementarily from increments and Cesàro.
Stirling is not used.
-/
noncomputable section
open scoped BigOperators Classical Topology
open Finset Filter
namespace LambertDigits.Probability

/-- The exact KL budget of a uniform permutation against q uniform sites. -/
def permutationBudget (q : ℕ) : ℝ :=
  (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ)

@[simp] theorem permutationBudget_null : permutationBudget 0 = 0 := by
  simp [permutationBudget]

theorem permutation_KL_eq_budget {q : ℕ} (hq : 0 < q) :
    kl (permutationLaw q).mass (fun x => ∏ i, permutationReference q i (x i)) =
      permutationBudget q := permutation_KL hq

/-- A nonasymptotic budget bound, including the empty source. -/
theorem permutationBudget_le (q : ℕ) : permutationBudget q ≤ (q : ℝ) := by
  by_cases hq : q = 0
  · subst q
    simp
  · have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hfr : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
    have hp : 0 < (q : ℝ) ^ q / (q.factorial : ℝ) :=
      div_pos (pow_pos hqr _) hfr
    have h := Real.log_le_log hp (Real.pow_div_factorial_le_exp (q : ℝ) hqr.le q)
    rw [Real.log_div (pow_ne_zero q hqr.ne') hfr.ne', Real.log_pow, Real.log_exp] at h
    exact h

/-- The KL budget is at most q, without a factorial asymptotic estimate. -/
theorem permutation_KL_le {q : ℕ} (hq : 0 < q) :
    kl (permutationLaw q).mass (fun x => ∏ i, permutationReference q i (x i)) ≤
      (q : ℝ) := by
  rw [permutation_KL_eq_budget hq]
  exact permutationBudget_le q

/-- The exact increment; the total logarithm convention covers n=0. -/
theorem permutation_budget_increment (n : ℕ) :
    permutationBudget (n + 1) - permutationBudget n =
      (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp [permutationBudget]
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsr : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfr : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    unfold permutationBudget
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hsr hfr, Real.log_div hsr hnr]
    ring

/-- Consecutive budget costs are squeezed between n/(n+1) and 1. -/
theorem permutation_budget_increment_bounds (n : ℕ) :
    1 - 1 / ((n : ℝ) + 1) ≤ permutationBudget (n + 1) - permutationBudget n ∧
    permutationBudget (n + 1) - permutationBudget n ≤ 1 := by
  rw [permutation_budget_increment]
  by_cases hn : n = 0
  · subst n
    norm_num
  · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr := div_pos hsr hnr
    constructor
    · calc
        _ = (n : ℝ) * (1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹) := by
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hnr.le
    · calc
        _ ≤ (n : ℝ) * ((((n : ℝ) + 1) / (n : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hnr.le
        _ = 1 := by field_simp; ring

/-- The budget increments converge to one. -/
theorem permutation_budget_increment_bound :
    Tendsto (fun n : ℕ => permutationBudget (n + 1) - permutationBudget n)
      atTop (𝓝 1) := by
  have hlo : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact hlo.squeeze tendsto_const_nhds
    (fun n => (permutation_budget_increment_bounds n).1)
    (fun n => (permutation_budget_increment_bounds n).2)

/-- Finite telescoping of the budget increments. -/
theorem permutation_budget_sum_increment (q : ℕ) :
    (∑ n ∈ range q, (permutationBudget (n + 1) - permutationBudget n)) =
      permutationBudget q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; ring

/-- K_q/q tends to one. -/
theorem permutation_budget_div_one :
    Tendsto (fun q : ℕ => permutationBudget q / (q : ℝ)) atTop (𝓝 1) := by
  have h := permutation_budget_increment_bound.cesaro
  simpa only [permutation_budget_sum_increment, div_eq_mul_inv, mul_comm] using h

#print axioms permutationBudget_le
#print axioms permutation_budget_div_one
end LambertDigits.Probability
