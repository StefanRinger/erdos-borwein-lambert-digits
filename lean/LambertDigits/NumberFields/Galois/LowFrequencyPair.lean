import LambertDigits.NumberFields.Galois.LowFrequencyKernel
import LambertDigits.Binary.PeriodicPairKernel

/-!
# Actual periodic class averages in the active low-frequency model

The local class is counted with its actual periodic source average.
The common active Poisson mean remains the same for all distances.
The conclusion uses the existing finite autocorrelation, the general
kernel weight bound, and the new kernel uniform in μ.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open LambertDigits.Binary.FiniteAutocorrelation LambertDigits.Binary.PeriodicPairKernel
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois

def activeModelKernelSum (P₀ : Set ℕ) (X u : ℝ) (S : Finset ℕ)
    (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, sourcesMean u (g b) *
    poissonDifferenceMean (activeTwoMean P₀ X u)
      (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))

theorem active_model_kernel_sum_period_error {t M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (ht : 0 < t) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X u C : ℝ} (hu : 1 ≤ u)
    (P₀ : Set ℕ) (S : Finset ℕ)
    (hC : (∑ b ∈ S, ‖poissonDifferenceMean (activeTwoMean P₀ X u)
      (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖) ≤ C) :
    ‖activeModelKernelSum P₀ X u S
        (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      ∑ b ∈ S, phaseCorrelation f t M b *
        poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ ≤
        ((2 * (t * M : ℕ) + 1) / u) * C := by
  let A : ℝ := (2 * (t * M : ℕ) + 1) / u
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold activeModelKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖(sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
        phaseCorrelation f t M b) * poissonDifferenceMean (activeTwoMean P₀ X u)
          (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := by
      simpa only [sub_mul] using norm_sum_le S (fun b =>
        (sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
          phaseCorrelation f t M b) * poissonDifferenceMean (activeTwoMean P₀ X u)
            (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ))))
    _ ≤ ∑ b ∈ S, A * ‖poissonDifferenceMean (activeTwoMean P₀ X u)
        (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := by
      apply sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (periodic_pair_sources_mean_error f ht hper hf b hu) (norm_nonneg _)
    _ ≤ A * C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hC hA

/-- The class factor is exactly `t·δ²/2` for every active set. -/
theorem active_model_kernel_sum_classes_uniform {t M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (ht : 0 < t) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖activeModelKernelSum P₀ X u (Icc 1 (scaledCollisionCutoff t X))
        (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
        (((t : ℝ) * (residueAverage (t * M) f) ^ 2 : ℝ) : ℂ) / 2‖ ≤ ε := by
  obtain ⟨C, hC, hweights⟩ := poisson_kernel_weights_bound
  have hf0 : ∀ n, 0 ≤ f n := by intro n; rcases hf n with h | h <;> simp [h]
  have hf1 : ∀ n, f n ≤ 1 := by intro n; rcases hf n with h | h <;> simp [h]
  have hrate : Tendsto (fun X => ((2 * (t * M : ℕ) + 1) / sqrt X) * C)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).mul_const C
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop 1, hrate.eventually (ge_mem_nhds hhalf),
    active_periodic_half_kernel_uniform ht (Nat.pos_of_ne_zero (NeZero.ne M))
      (phaseCorrelation f t M) (phaseCorrelation_periodic f)
      (phaseCorrelation_norm_le_one f ht hf0 hf1) (phaseCorrelation_even f)
      (ε / 2) hhalf] with X hsqrt hL hsmall hlimit
  intro P₀ u hu
  have hue : 1 ≤ u := hsqrt.trans hu.1
  have herror := active_model_kernel_sum_period_error f ht hper hf hue P₀
    (Icc 1 (scaledCollisionCutoff t X))
    (hweights _ (active_two_mean_nonneg P₀ X u) _ hL _)
  have hbound : ((2 * (t * M : ℕ) + 1) / u) * C ≤ ε / 2 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hu.1) hC.le
  have hp := hlimit P₀ u hu
  rw [phaseCorrelation_periodMean_single_phase f ht ξ hphase] at hp
  have he : ‖activeModelKernelSum P₀ X u (Icc 1 (scaledCollisionCutoff t X))
      (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      periodicPoissonKernelSum (phaseCorrelation f t M)
        (activeTwoMean P₀ X u) (L₀ X) (scaledCollisionCutoff t X)‖ ≤ ε / 2 :=
    herror.trans hbound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hp).trans_eq (by ring))

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.active_model_kernel_sum_period_error
#print axioms LambertDigits.NumberFields.Galois.active_model_kernel_sum_classes_uniform
