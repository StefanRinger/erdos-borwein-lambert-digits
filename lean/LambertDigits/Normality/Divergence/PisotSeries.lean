import LambertDigits.Normality.Divergence.Growth
import LambertDigits.Pisot.Transfer.BilateralTruncation

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: thm:J (Theorem 7.1), absolute convergence of the actual positive-index series. -/
theorem summable_betaSeries_of_polynomial_bound {β C : ℝ} {e : ℕ}
    (hβ : 1 < β) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 < β := by linarith
  have hr : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ0)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hs := (summable_nat_add_iff 1).mpr
    ((summable_pow_mul_geometric_of_norm_lt_one e hr).mul_left C)
  refine hs.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 _)]
  calc
    _ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ e) / β ^ (n + 1) :=
      div_le_div_of_nonneg_right (hbound _ (by omega)) (pow_nonneg hβ0.le _)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

/-- Paper: thm:J (Theorem 7.1), absolute convergence of the actual positive-index series. -/
theorem hasSum_betaSeries_of_polynomial_bound {β C : ℝ} {e : ℕ}
    (hβ : 1 < β) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  rw [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
  exact (summable_betaSeries_of_polynomial_bound hβ hbound).hasSum

/-- Paper: thm:J (Theorem 7.1), absolute convergence of the actual positive-index series. -/
theorem hasSum_betaSeries_divergent {β : ℝ} (hβ : 1 < β)
    {a : ℕ} {u : ℕ → ℤ} (hu : IsMStarDiv a u) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  obtain ⟨C, hC, e, hbound⟩ := polynomialGrowth hu
  exact hasSum_betaSeries_of_polynomial_bound hβ hbound

#print axioms hasSum_betaSeries_divergent
end LambertDigits.Normality.Divergence
