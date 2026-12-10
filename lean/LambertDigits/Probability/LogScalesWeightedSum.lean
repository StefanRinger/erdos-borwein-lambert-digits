import LambertDigits.Probability.LogScalesGeometry

/-! Discrete summation of vanishing shell errors, without measure-theoretic assumptions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset
namespace LambertDigits.Probability

/-- A fixed initial part plus a small later fraction controls every prefix sum. -/
theorem log_shell_weighted_sum_le (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (N : ℕ) {eps : ℝ} (heps : 0 ≤ eps) (htail : ∀ j, N ≤ j → a j ≤ eps) (n : ℕ) :
    (∑ j ∈ range n, logShellWidth j * a j) ≤
      (∑ j ∈ range N, logShellWidth j * a j) + eps * logShellTime n := by
  have hprefix : (∑ j ∈ range n, if j < N then logShellWidth j * a j else 0) ≤
      ∑ j ∈ range N, logShellWidth j * a j := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    · intro j _ _
      exact mul_nonneg (log_shell_width_pos j).le (ha0 j)
  calc
    _ ≤ ∑ j ∈ range n,
        ((if j < N then logShellWidth j * a j else 0) + eps * logShellWidth j) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j < N
      · simp only [hj, if_true]
        exact le_add_of_nonneg_right (mul_nonneg heps (log_shell_width_pos j).le)
      · simp only [hj, if_false, zero_add]
        calc
          _ ≤ logShellWidth j * eps :=
            mul_le_mul_of_nonneg_left (htail j (Nat.le_of_not_gt hj)) (log_shell_width_pos j).le
          _ = _ := mul_comm _ _
    _ = (∑ j ∈ range n, if j < N then logShellWidth j * a j else 0) +
        eps * (∑ j ∈ range n, logShellWidth j) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ (∑ j ∈ range N, logShellWidth j * a j) + eps * logShellTime n := by
      apply add_le_add hprefix
      rw [log_shell_widths_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) heps

/-- The entire weighted error sum is small relative to the final logarithmic boundary. -/
theorem log_shell_weighted_sum_zero (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (∑ j ∈ range n, logShellWidth j * a j) / logShellTime n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have heps2 : (0 : ℝ) < eps / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (eventually_lt_nhds heps2))
  let C : ℝ := ∑ j ∈ range N, logShellWidth j * a j
  have hC : Tendsto (fun n => C / logShellTime n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_shell_time_tendsto
  filter_upwards [hC.eventually (eventually_lt_nhds heps2)] with n hn
  have hnonneg : 0 ≤ (∑ j ∈ range n, logShellWidth j * a j) / logShellTime n := by
    apply div_nonneg
    · exact sum_nonneg (fun j _ => mul_nonneg (log_shell_width_pos j).le (ha0 j))
    · exact (log_shell_time_pos n).le
  have hb := log_shell_weighted_sum_le a ha0 N heps2.le (fun j hj => (hN j hj).le) n
  have hdiv : (∑ j ∈ range n, logShellWidth j * a j) / logShellTime n ≤
      C / logShellTime n + eps / 2 := by
    calc
      _ ≤ (C + (eps / 2) * logShellTime n) / logShellTime n :=
        div_le_div_of_nonneg_right hb (log_shell_time_pos n).le
      _ = _ := by
        rw [add_div, mul_div_cancel_right₀ _ (log_shell_time_pos n).ne']
  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith

#print axioms log_shell_weighted_sum_zero
end LambertDigits.Probability
