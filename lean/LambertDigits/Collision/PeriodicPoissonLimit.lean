import LambertDigits.Collision.PeriodicKernelNorm
import LambertDigits.Collision.PeriodicPoissonIdentity
import LambertDigits.Collision.PoissonKernelBound

/-!
# Poisson limit for a fixed even periodic pair weight

The fixed modulus q is quantified
outside the limit in X. The Poisson sum equals its period average
exactly once L₀≥2q; only the already controlled tail and zero gap
errors then remain.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem poisson_periodicKernelSymmetricSum_error {μ L a B : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hB : 0 ≤ B) (A : ℤ → ℂ) (m : ℂ)
    (hglobal : ∀ J, ‖periodicKernelSymmetricSum A L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / 2 →
      ‖periodicKernelSymmetricSum A L K J - m‖ ≤ a) :
    ‖poissonDifferenceMean μ (periodicKernelSymmetricSum A L K) - m‖ ≤
      a + (B + ‖m‖) * poissonDifferenceTail μ ((K : ℝ) / 2) := by
  have hsub := poisson_difference_mean_sub hμ (periodicKernelSymmetricSum A L K) (fun _ => m)
    (M := max B ‖m‖) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => le_max_right B ‖m‖)
  rw [poisson_difference_mean_const hμ m] at hsub
  rw [hsub]
  apply poisson_difference_mean_two_bounds hμ ha (add_nonneg hB (norm_nonneg m)) _ _ hcentral
  intro J
  exact (norm_sub_le _ _).trans (add_le_add (hglobal J) le_rfl)

/-- The ordered limit for every periodic weight fixed in advance. -/
theorem poisson_periodic_symmetric_kernel_sum_uniform {q : ℕ} (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
        (periodicKernelSymmetricSum A (L₀ X) (H X)) - periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := periodicKernelSymmetricSum_norm_bound
  obtain ⟨C, hC, hcentral⟩ := periodicKernelSymmetricSum_truncation_bound
  let m : ℂ := periodicWeightMean q A
  have htailRate : Tendsto (fun X => (B + ‖m‖) * (16 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    have hh := (poisson_difference_scale_rate_tendsto 2).const_mul (B + ‖m‖)
    norm_num only [show (8 : ℝ) * 2 = 16 by norm_num, mul_zero] at hh
    exact hh
  have htotal : Tendsto (fun X => C * (L₀ X / (H X : ℝ)) +
      (B + ‖m‖) * (16 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (L₀_div_H_tendsto.const_mul C).add htailRate
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop (2 * (q : ℝ)),
    two_shift_mean_uniform_le_two_lambda, htotal.eventually (ge_mem_nhds hε)]
    with X hlam hL hμup herror
  intro u hu
  let μ : ℝ := ModelImport.mean (twoShiftPrimeWindow X u)
  have hμ : 0 ≤ μ := ModelImport.mean_nonneg _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 1 ≤ L₀ X := by linarith
  have hKcast : (1 : ℝ) ≤ H X :=
    (one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans (Nat.le_ceil _)
  have hK : 1 ≤ H X := by exact_mod_cast hKcast
  have htail : poissonDifferenceTail μ ((H X : ℝ) / 2) ≤ 16 / lambda X ^ (3 : ℕ) := by
    have hh := poisson_difference_tail_le_scale_rate hlam (by norm_num : (0 : ℝ) ≤ 2)
      hμ (hμup u hu)
    norm_num only [show (8 : ℝ) * 2 = 16 by norm_num] at hh
    exact hh
  have hs := poisson_periodicKernelSymmetricSum_error hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL1 (H X) A hA)
    (hcentral q hq (L₀ X) hL (H X) hK A hper hA)
  refine hs.trans (le_trans ?_ herror)
  calc
    C * L₀ X / (H X : ℝ) + (B + ‖m‖) * poissonDifferenceTail μ ((H X : ℝ) / 2) ≤
        C * L₀ X / (H X : ℝ) + (B + ‖m‖) * (16 / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg _)))
    _ = _ := by ring

/-- The positive unordered sum: half the fixed period average. -/
theorem periodic_poisson_kernel_sum_uniform {q : ℕ} (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖periodicPoissonKernelSum A (ModelImport.mean (twoShiftPrimeWindow X u))
        (L₀ X) (H X) - periodicWeightMean q A / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [poisson_periodic_symmetric_kernel_sum_uniform hq A hper hA ε hε,
    hzero.eventually (ge_mem_nhds hε), L₀_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro u hu
  have hμ := ModelImport.mean_nonneg (twoShiftPrimeWindow X u)
  have hz : ‖A 0 * poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
      (fun J => kernel (L₀ X) J)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
          (fun J => kernel (L₀ X) J)‖ := mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)
      _ = ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
          (fun J => kernel (L₀ X) J)‖ := one_mul _
      _ ≤ C / L₀ X := norm_poisson_difference_mean_le hμ _ (fun J => hkernel (L₀ X) hL J)
      _ ≤ ε := hnull
  have hh := periodic_poisson_kernel_sum_half_bound hμ hL A hA heven
    (periodicWeightMean q A) (hsym u hu) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

#print axioms poisson_periodic_symmetric_kernel_sum_uniform
#print axioms periodic_poisson_kernel_sum_uniform

end LambertDigits.Collision
