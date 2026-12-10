import LambertDigits.Collision.PeriodicKernelTruncation
import LambertDigits.Collision.PoissonExpectation

/-!
# Exact halving with an even periodic pair weight

Only after finite summation and
Poisson expectation is the zero gap subtracted and the result halved.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def periodicPoissonKernelSum (A : ℤ → ℂ) (μ L : ℝ) (K : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 K, A b * poissonDifferenceMean μ
    (fun J => kernel L ((J : ℝ) - (b : ℝ)))

theorem poisson_periodicKernelSymmetricSum_identity {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (K : ℕ) (A : ℤ → ℂ)
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b) :
    poissonDifferenceMean μ (periodicKernelSymmetricSum A L K) =
      A 0 * poissonDifferenceMean μ (fun J => kernel L J) +
        2 * periodicPoissonKernelSum A μ L K := by
  obtain ⟨C, hC, hk⟩ := kernel_uniform_bound
  let S : Finset ℕ := Icc 1 K
  let F : ℕ → ℤ → ℂ := fun b J =>
    A b * kernel L ((J : ℝ) - (b : ℝ)) +
      A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ))
  have hm (b : ℤ) (x : ℝ) : ‖A b * kernel L x‖ ≤ C / L := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (hk L hL x)
  have hF (b : ℕ) (J : ℤ) : ‖F b J‖ ≤ 2 * (C / L) := by
    exact (norm_add_le _ _).trans (by have h₁ := hm b ((J : ℝ) - b); have h₂ := hm (-(b : ℤ)) ((J : ℝ) + b); linarith)
  have hsum (J : ℤ) : ‖∑ b ∈ S, F b J‖ ≤ (S.card : ℝ) * (2 * (C / L)) := by
    calc
      _ ≤ ∑ b ∈ S, ‖F b J‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S, 2 * (C / L) := sum_le_sum (fun b hb => hF b J)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  change poissonDifferenceMean μ (fun J => A 0 * kernel L J + ∑ b ∈ S, F b J) = _
  rw [poisson_difference_mean_add hμ _ _ (fun J => hm 0 J) hsum,
    poisson_difference_mean_const_mul]
  rw [poisson_difference_mean_finset_sum hμ S F (fun _ => 2 * (C / L))
    (fun b hb J => hF b J)]
  have he (b : ℕ) : poissonDifferenceMean μ (F b) =
      2 * (A b * poissonDifferenceMean μ (fun J => kernel L ((J : ℝ) - (b : ℝ)))) := by
    dsimp only [F]
    rw [poisson_difference_mean_add hμ _ _
      (fun J => hm b ((J : ℝ) - (b : ℝ)))
      (fun J => hm (-(b : ℤ)) ((J : ℝ) + (b : ℝ))),
      poisson_difference_mean_const_mul, poisson_difference_mean_const_mul,
      poisson_kernel_plus_eq_minus, heven]
    ring
  simp_rw [he]
  rw [← mul_sum]
  rfl

theorem periodic_poisson_kernel_sum_half_bound {μ L a b : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (A : ℤ → ℂ)
    (hA : ∀ c, ‖A c‖ ≤ 1) (heven : ∀ c, A (-c) = A c) (m : ℂ)
    (hsym : ‖poissonDifferenceMean μ (periodicKernelSymmetricSum A L K) - m‖ ≤ a)
    (hzero : ‖A 0 * poissonDifferenceMean μ (fun J => kernel L J)‖ ≤ b) :
    ‖periodicPoissonKernelSum A μ L K - m / 2‖ ≤ (a + b) / 2 := by
  have he := poisson_periodicKernelSymmetricSum_identity hμ hL K A hA heven
  have hd : periodicPoissonKernelSum A μ L K - m / 2 =
      ((poissonDifferenceMean μ (periodicKernelSymmetricSum A L K) - m) -
        A 0 * poissonDifferenceMean μ (fun J => kernel L J)) / 2 := by
    rw [he]
    ring
  rw [hd, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add hsym hzero)) (by norm_num : (0 : ℝ) ≤ 2)

#print axioms poisson_periodicKernelSymmetricSum_identity
#print axioms periodic_poisson_kernel_sum_half_bound

end LambertDigits.Collision
