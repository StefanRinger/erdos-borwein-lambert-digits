import LambertDigits.NumberFields.Galois.LowFrequencyModel
import LambertDigits.Binary.ScaledPoissonKernel

/-!
# The low-frequency kernel is independent of the active prime density

The existing finite lattice and truncation estimates already apply
to every Poisson mean. Here only the fixed full-prime mass in the original
limit is replaced by an arbitrary μ between 0 and 2λ. The period average
and the factor 1/2 remain unchanged.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois

/-- Universal mean bound: a common threshold for all μ in `[0,2λ]`;
the lattice average contains no factor κ₀. -/
theorem poisson_periodic_kernel_uniform {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      ‖poissonDifferenceMean μ
        (periodicKernelSymmetricSum A (L₀ X) (scaledCollisionCutoff t X)) -
          periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := periodicKernelSymmetricSum_norm_bound
  obtain ⟨C, hC, hcentral⟩ := periodicKernelSymmetricSum_truncation_bound
  let m : ℂ := periodicWeightMean q A
  have hrate : Tendsto (fun X => C * (L₀ X / (scaledCollisionCutoff t X : ℝ)) +
      (B + ‖m‖) * (64 * (t : ℝ) ^ (2 : ℕ) / lambda X ^ (3 : ℕ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (L₀_div_scaledCollisionCutoff_tendsto ht |>.const_mul C).add
        (scaledPoissonTailRate_tendsto t |>.const_mul (B + ‖m‖))
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop (2 * (q : ℝ)),
    scaledCollisionCutoff_eventually_bounds ht,
    hrate.eventually (ge_mem_nhds hε)] with X hlam hL hK herror
  intro μ hμ hμup
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 1 ≤ L₀ X := by linarith
  have htail := poisson_difference_tail_scaled_le ht hlam hμ hμup hK.2.2
  have hfinite := poisson_periodicKernelSymmetricSum_error hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL1 (scaledCollisionCutoff t X) A hA)
    (hcentral q hq (L₀ X) hL (scaledCollisionCutoff t X) hK.1 A hper hA)
  refine hfinite.trans (le_trans ?_ herror)
  simpa only [mul_div_assoc] using
    add_le_add (le_refl (C * L₀ X / (scaledCollisionCutoff t X : ℝ)))
      (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg m)))

/-- Unordered positive distances: the same half-period average. -/
theorem poisson_periodic_half_kernel_uniform {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      ‖periodicPoissonKernelSum A μ (L₀ X) (scaledCollisionCutoff t X) -
        periodicWeightMean q A / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [poisson_periodic_kernel_uniform ht hq A hper hA ε hε,
    hzero.eventually (ge_mem_nhds hε), L₀_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro μ hμ hμup
  have hz : ‖A 0 * poissonDifferenceMean μ (fun J => kernel (L₀ X) J)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖poissonDifferenceMean μ (fun J => kernel (L₀ X) J)‖ :=
        mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ C / L₀ X := norm_poisson_difference_mean_le hμ _
        (fun J => hkernel (L₀ X) hL J)
      _ ≤ ε := hnull
  have hh := periodic_poisson_kernel_sum_half_bound hμ hL A hA heven
    (periodicWeightMean q A) (hsym μ hμ hμup) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

/-- Specialization to the common actual active window mean;
the active set may be chosen freely after the threshold. -/
theorem active_periodic_half_kernel_uniform {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖periodicPoissonKernelSum A (activeTwoMean P₀ X u)
        (L₀ X) (scaledCollisionCutoff t X) -
        periodicWeightMean q A / 2‖ ≤ ε := by
  filter_upwards [poisson_periodic_half_kernel_uniform ht hq A hper hA heven ε hε,
    active_two_mean_uniform_le_two_lambda] with X hkernel hμ
  intro P₀ u hu
  exact hkernel _ (active_two_mean_nonneg P₀ X u) (hμ P₀ u hu)

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.poisson_periodic_kernel_uniform
#print axioms LambertDigits.NumberFields.Galois.poisson_periodic_half_kernel_uniform
#print axioms LambertDigits.NumberFields.Galois.active_periodic_half_kernel_uniform
