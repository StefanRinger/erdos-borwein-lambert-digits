import LambertDigits.Collision.PeriodicKernelTruncation

/-!
# Uniform norm of the weighted symmetric kernel sum

The bound is independent of the period length and truncation window.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem periodicKernelSymmetricSum_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ,
      ∀ A : ℤ → ℂ, (∀ b, ‖A b‖ ≤ 1) → ∀ J : ℤ,
        ‖periodicKernelSymmetricSum A L K J‖ ≤ C := by
  obtain ⟨C₀, hC₀, hnull⟩ := kernel_uniform_bound
  obtain ⟨C₁, hC₁, hsum⟩ := kernel_nat_finset_norm_bound
  refine ⟨C₀ + 2 * C₁, by positivity, ?_⟩
  intro L hL K A hA J
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hm (b : ℤ) (x : ℝ) : ‖A b * kernel L x‖ ≤ ‖kernel L x‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq (one_mul _)
  have hzero : ‖A 0 * kernel L J‖ ≤ C₀ :=
    (hm 0 J).trans ((hnull L hLp J).trans (div_le_self hC₀.le hL))
  have hminus : (∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) - (b : ℝ))‖) ≤ C₁ := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hsum L hL (Icc 1 K) J
  have hplus := hsum L hL (Icc 1 K) (-J)
  have he (b : ℕ) : kernel L (((-J - (b : ℤ) : ℤ) : ℝ)) =
      kernel L ((J : ℝ) + (b : ℝ)) := by
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      show -(J : ℝ) - (b : ℝ) = -((J : ℝ) + (b : ℝ)) by ring, kernel_even]
  simp_rw [he] at hplus
  calc
    ‖periodicKernelSymmetricSum A L K J‖ ≤ ‖A 0 * kernel L J‖ +
        ‖∑ b ∈ Icc 1 K, (A b * kernel L ((J : ℝ) - (b : ℝ)) +
          A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ)))‖ := norm_add_le _ _
    _ ≤ ‖A 0 * kernel L J‖ + ∑ b ∈ Icc 1 K,
        ‖A b * kernel L ((J : ℝ) - (b : ℝ)) +
          A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ))‖ :=
      add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ C₀ + ∑ b ∈ Icc 1 K,
        (‖kernel L ((J : ℝ) - (b : ℝ))‖ + ‖kernel L ((J : ℝ) + (b : ℝ))‖) := by
      apply add_le_add hzero
      apply sum_le_sum
      intro b hb
      exact (norm_add_le _ _).trans (add_le_add (hm _ _) (hm _ _))
    _ = C₀ + ((∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) - (b : ℝ))‖) +
        ∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) + (b : ℝ))‖) := by rw [sum_add_distrib]
    _ ≤ C₀ + 2 * C₁ := by linarith

#print axioms periodicKernelSymmetricSum_norm_bound

end LambertDigits.Collision
