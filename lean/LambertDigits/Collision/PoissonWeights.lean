import LambertDigits.Collision.PoissonExpectation
import LambertDigits.Collision.KernelNatDistances

/-!
# Absolute weight mass of the Poisson kernel coefficients

The test is summed before expectation.
The fixed periodic mark approximation therefore costs no factor H.
The expected absolute kernel mass is uniformly bounded.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- A finite Jensen bound with no loss from the number of summands.
The complex phases are chosen after taking expectation. -/
theorem sum_norm_poisson_difference_mean_le {μ : ℝ} (hμ : 0 ≤ μ)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) {B : ℝ}
    (hB : ∀ j, (∑ i ∈ S, ‖F i j‖) ≤ B) :
    (∑ i ∈ S, ‖poissonDifferenceMean μ (F i)‖) ≤ B := by
  choose c hc he using fun i : I => Complex.exists_norm_eq_mul_self (poissonDifferenceMean μ (F i))
  have htest (i : I) (hi : i ∈ S) (j : ℤ) : ‖c i * F i j‖ ≤ M i := by
    rw [norm_mul, hc, one_mul]
    exact hF i hi j
  have hsum (j : ℤ) : ‖∑ i ∈ S, c i * F i j‖ ≤ B := by
    calc
      _ ≤ ∑ i ∈ S, ‖c i * F i j‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, ‖F i j‖ := by simp only [norm_mul, hc, one_mul]
      _ ≤ _ := hB j
  have hh := norm_sum_poisson_difference_mean_le hμ S (fun i j => c i * F i j) M htest hsum
  simp_rw [poisson_difference_mean_const_mul] at hh
  have hs : (∑ i ∈ S, c i * poissonDifferenceMean μ (F i)) =
      ((∑ i ∈ S, ‖poissonDifferenceMean μ (F i)‖ : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (he i).symm
  rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun i hi => norm_nonneg _))] at hh
  exact hh

/-- Uniform absolute mass, also for arbitrary finite gap sets. -/
theorem poisson_kernel_weights_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L →
      ∀ S : Finset ℕ,
        (∑ b ∈ S, ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (b : ℝ)))‖) ≤ C := by
  obtain ⟨C, hC, hk⟩ := kernel_nat_finset_norm_bound
  obtain ⟨C₀, hC₀, hpoint⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro μ hμ L hL S
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply sum_norm_poisson_difference_mean_le hμ S _ (fun _ => C₀ / L)
  · intro b hb J
    exact hpoint L hLp _
  · intro J
    simpa only [Int.cast_sub, Int.cast_natCast] using hk L hL S J

#print axioms sum_norm_poisson_difference_mean_le
#print axioms poisson_kernel_weights_bound

end LambertDigits.Collision
