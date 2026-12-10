import LambertDigits.Collision.PoissonKernelMean
import LambertDigits.Collision.PoissonKernelIdentity
import LambertDigits.Collision.KernelTruncation

/-!
# Limit 1/2 of the positive Poisson kernel sum

The full ordered grid value is 1.
Product symmetry and evenness of the kernel give exactly half after
subtracting the zero term. The errors are `O(L₀/H)`, `O(µ/H²)` and
`O(1/L₀)`. All bounds apply at every inner scale √X ≤ u ≤ X under
the same outer threshold. No local limit theorem is used.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Pointwise truncation and the actual tail probability control the
full Poisson expectation. -/
theorem poisson_kernelSymmetricSum_error {μ L a B : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hglobal : ∀ J, ‖kernelSymmetricSum L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / 2 →
      ‖kernelSymmetricSum L K J - 1‖ ≤ a) :
    ‖poissonDifferenceMean μ (kernelSymmetricSum L K) - 1‖ ≤
      a + (B + 1) * poissonDifferenceTail μ ((K : ℝ) / 2) := by
  have hsub := poisson_difference_mean_sub hμ (kernelSymmetricSum L K) (fun _ => (1 : ℂ))
    (M := max B 1) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => by simpa only [norm_one] using le_max_right B (1 : ℝ))
  rw [poisson_difference_mean_const hμ 1] at hsub
  rw [hsub]
  apply poisson_difference_mean_two_bounds hμ ha (by linarith) _ _ hcentral
  intro J
  calc
    _ ≤ ‖kernelSymmetricSum L K J‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ B + 1 := by simpa only [norm_one] using add_le_add (hglobal J) (le_refl (1 : ℝ))

/-- The unmarked Poisson limit for ordered pairs before halving. -/
theorem poisson_symmetric_kernel_sum_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
        (kernelSymmetricSum (L₀ X) (H X)) - 1‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := kernelSymmetricSum_norm_bound
  obtain ⟨A, hA, hcentral⟩ := kernelSymmetricSum_truncation_bound
  have htailRate : Tendsto (fun X => (B + 1) * (16 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    have hh := (poisson_difference_scale_rate_tendsto 2).const_mul (B + 1)
    norm_num only [show (8 : ℝ) * 2 = 16 by norm_num, mul_zero] at hh
    exact hh
  have htotal : Tendsto (fun X => A * (L₀ X / (H X : ℝ)) +
      (B + 1) * (16 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (L₀_div_H_tendsto.const_mul A).add htailRate
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, L₀_tendsto.eventually_ge_atTop 2,
    two_shift_mean_uniform_le_two_lambda, htotal.eventually (ge_mem_nhds hε)]
    with X hlam hL hμup herror
  intro u hu
  let μ : ℝ := ModelImport.mean (twoShiftPrimeWindow X u)
  have hμ : 0 ≤ μ := ModelImport.mean_nonneg _
  have hLp : 0 < L₀ X := by linarith
  have hKcast : (1 : ℝ) ≤ H X :=
    (one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans (Nat.le_ceil _)
  have hK : 1 ≤ H X := by exact_mod_cast hKcast
  have htail : poissonDifferenceTail μ ((H X : ℝ) / 2) ≤ 16 / lambda X ^ (3 : ℕ) := by
    have hh := poisson_difference_tail_le_scale_rate hlam (by norm_num : (0 : ℝ) ≤ 2)
      hμ (hμup u hu)
    norm_num only [show (8 : ℝ) * 2 = 16 by norm_num] at hh
    exact hh
  have hs := poisson_kernelSymmetricSum_error hμ (by positivity) hB.le
    (hglobal (L₀ X) (by linarith) (H X)) (hcentral (L₀ X) hL (H X) hK)
  refine hs.trans (le_trans ?_ herror)
  calc
    A * L₀ X / (H X : ℝ) + (B + 1) * poissonDifferenceTail μ ((H X : ℝ) / 2) ≤
        A * L₀ X / (H X : ℝ) + (B + 1) * (16 / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by linarith))
    _ = _ := by ring

/-- The positive unordered limit 1/2 for the collision pairs actually
modeled. Outer X and inner u remain separate. -/
theorem poisson_kernel_sum_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖poissonKernelSum (ModelImport.mean (twoShiftPrimeWindow X u))
        (L₀ X) (H X) - (1 / 2 : ℂ)‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [poisson_symmetric_kernel_sum_uniform ε hε,
    hzero.eventually (ge_mem_nhds hε), L₀_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro u hu
  have hμ := ModelImport.mean_nonneg (twoShiftPrimeWindow X u)
  have hz : ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
      (fun J => kernel (L₀ X) J)‖ ≤ ε :=
    (norm_poisson_difference_mean_le hμ _ (fun J => hkernel (L₀ X) hL J)).trans hnull
  have hh := poisson_kernel_sum_half_bound hμ hL (hsym u hu) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

#print axioms poisson_kernelSymmetricSum_error
#print axioms poisson_symmetric_kernel_sum_uniform
#print axioms poisson_kernel_sum_uniform

end LambertDigits.Collision
