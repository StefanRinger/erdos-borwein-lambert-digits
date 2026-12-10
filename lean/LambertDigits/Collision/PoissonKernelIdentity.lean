import LambertDigits.Collision.PoissonSymmetry
import LambertDigits.Collision.PoissonExpectation

/-!
# Exactly half the symmetric Poisson kernel sum

Before any limit, the positive finite sum is exactly half the
symmetric expectation after subtracting the zero gap.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Finite summation may be interchanged with the actual Poisson product.
Product symmetry then replaces each negative gap. -/
theorem poisson_kernelSymmetricSum_identity {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L)
    (K : ℕ) :
    poissonDifferenceMean μ (kernelSymmetricSum L K) =
      poissonDifferenceMean μ (fun J => kernel L J) + 2 * poissonKernelSum μ L K := by
  obtain ⟨C, hC, hk⟩ := kernel_uniform_bound
  let S : Finset ℕ := Icc 1 K
  let F : ℕ → ℤ → ℂ := fun b J =>
    kernel L ((J : ℝ) - (b : ℝ)) + kernel L ((J : ℝ) + (b : ℝ))
  have hF (b : ℕ) (J : ℤ) : ‖F b J‖ ≤ 2 * (C / L) := by
    have hm := hk L hL ((J : ℝ) - (b : ℝ))
    have hp := hk L hL ((J : ℝ) + (b : ℝ))
    exact (norm_add_le _ _).trans (by linarith)
  have hsum (J : ℤ) : ‖∑ b ∈ S, F b J‖ ≤ (S.card : ℝ) * (2 * (C / L)) := by
    calc
      _ ≤ ∑ b ∈ S, ‖F b J‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S, 2 * (C / L) := sum_le_sum (fun b hb => hF b J)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  change poissonDifferenceMean μ (fun J => kernel L J + ∑ b ∈ S, F b J) = _
  rw [poisson_difference_mean_add hμ _ _ (fun J => hk L hL J) hsum]
  rw [poisson_difference_mean_finset_sum hμ S F (fun _ => 2 * (C / L))
    (fun b hb J => hF b J)]
  have he (b : ℕ) : poissonDifferenceMean μ (F b) =
      2 * poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) - (b : ℝ))) := by
    dsimp only [F]
    rw [poisson_difference_mean_add hμ _ _
      (fun J => hk L hL ((J : ℝ) - (b : ℝ)))
      (fun J => hk L hL ((J : ℝ) + (b : ℝ))),
      poisson_kernel_plus_eq_minus]
    ring
  simp_rw [he]
  rw [← mul_sum]
  rfl

/-- A quantitative contract requiring only the symmetric expectation and
the zero gap. Both errors are measured in the complex norm. -/
theorem poisson_kernel_sum_half_bound {μ L a b : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (hL : 0 < L)
    (hsym : ‖poissonDifferenceMean μ (kernelSymmetricSum L K) - 1‖ ≤ a)
    (hzero : ‖poissonDifferenceMean μ (fun J => kernel L J)‖ ≤ b) :
    ‖poissonKernelSum μ L K - (1 / 2 : ℂ)‖ ≤ (a + b) / 2 := by
  have he := poisson_kernelSymmetricSum_identity hμ hL K
  have hd : poissonKernelSum μ L K - (1 / 2 : ℂ) =
      ((poissonDifferenceMean μ (kernelSymmetricSum L K) - 1) -
        poissonDifferenceMean μ (fun J => kernel L J)) / 2 := by
    rw [he]
    ring
  rw [hd, norm_div]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add hsym hzero)) (by norm_num : (0 : ℝ) ≤ 2)

#print axioms poisson_kernelSymmetricSum_identity
#print axioms poisson_kernel_sum_half_bound

end LambertDigits.Collision
