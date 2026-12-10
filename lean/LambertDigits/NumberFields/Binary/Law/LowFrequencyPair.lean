import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftTest
import LambertDigits.NumberFields.Binary.Law.KernelUniform
import LambertDigits.NumberFields.Binary.Law.WeightedKernel
import LambertDigits.NumberFields.Binary.Law.PrimeColors
import LambertDigits.Binary.PeriodicPairKernel

/-! # Actual periodic class averages for the full weighted difference

all exponent classes remain in the common law.

The local class is counted with its actual periodic source average.
The common active Poisson mean remains the same for all distances.
The conclusion uses the existing finite autocorrelation, the general
kernel weight bound, and the new kernel uniform in μ.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open LambertDigits.Binary.FiniteAutocorrelation LambertDigits.Binary.PeriodicPairKernel
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The actual means of every prime multiplier class in the common window. -/
def middleMean (X u : ℝ) : Fin (d.factors.maxMultiplier + 1) → ℝ :=
  coloredMeans (twoShiftPrimeWindow X u) d.factors.primeColor

theorem middleMean_nonneg (X u : ℝ) (i : Fin (d.factors.maxMultiplier + 1)) :
    0 ≤ d.middleMean X u i := colored_means_nonneg _ _ _

/-- Expectation under the actual weighted difference law. -/
def poissonMean (X u : ℝ) (F : ℤ → ℂ) : ℂ :=
  WeightedPoisson.mean Fin.val (d.middleMean X u) (d.middleMean_nonneg X u) F

/-- The actual periodic source average times the common full Poisson law. -/
def modelKernelSum (X u : ℝ) (S : Finset ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ S, sourcesMean u (g b) *
    d.poissonMean X u (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))

theorem model_kernel_sum_period_error {M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X u C : ℝ} (hu : 1 ≤ u)
    (S : Finset ℕ)
    (hC : (∑ b ∈ S, ‖d.poissonMean X u
      (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖) ≤ C) :
    ‖d.modelKernelSum X u S
        (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      ∑ b ∈ S, phaseCorrelation f t M b *
        d.poissonMean X u
          (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ ≤
        ((2 * (t * M : ℕ) + 1) / u) * C := by
  let A : ℝ := (2 * (t * M : ℕ) + 1) / u
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold modelKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖(sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
        phaseCorrelation f t M b) * d.poissonMean X u
          (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := by
      simpa only [sub_mul] using norm_sum_le S (fun b =>
        (sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
          phaseCorrelation f t M b) * d.poissonMean X u
            (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ))))
    _ ≤ ∑ b ∈ S, A * ‖d.poissonMean X u
        (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := by
      apply sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (periodic_pair_sources_mean_error f d.one_le_t hper hf b hu) (norm_nonneg _)
    _ ≤ A * C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hC hA

/-- The class factor is exactly `t·δ²/2` for every active set. -/
theorem model_kernel_sum_classes_uniform {M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖d.modelKernelSum X u (Icc 1 (scaledCollisionCutoff t X))
        (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
        (((t : ℝ) * (residueAverage (t * M) f) ^ 2 : ℝ) : ℂ) / 2‖ ≤ ε := by
  obtain ⟨C, hC, hweights⟩ := WeightedPoisson.kernelWeightsBound (ι := Fin (d.factors.maxMultiplier + 1))
  have ht : 0 < t := d.one_le_t
  have hf0 : ∀ n, 0 ≤ f n := by intro n; rcases hf n with h | h <;> simp [h]
  have hf1 : ∀ n, f n ≤ 1 := by intro n; rcases hf n with h | h <;> simp [h]
  have hrate : Tendsto (fun X => ((2 * (t * M : ℕ) + 1) / sqrt X) * C)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).mul_const C
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop 1, hrate.eventually (ge_mem_nhds hhalf),
    WeightedPoisson.periodicKernel_half_uniform Fin.val ht (Nat.pos_of_ne_zero (NeZero.ne M))
      (phaseCorrelation f t M) (phaseCorrelation_periodic f)
      (phaseCorrelation_norm_le_one f ht hf0 hf1) (phaseCorrelation_even f)
      (ε / 2) hhalf, colored_means_uniform_le_two_lambda (ι := Fin (d.factors.maxMultiplier + 1))]
    with X hsqrt hL hsmall hlimit hmeans
  intro u hu
  have hue : 1 ≤ u := hsqrt.trans hu.1
  have herror := d.model_kernel_sum_period_error f hper hf hue
    (Icc 1 (scaledCollisionCutoff t X))
    (hweights Fin.val (d.middleMean X u) (d.middleMean_nonneg X u) _ hL _)
  have hbound : ((2 * (t * M : ℕ) + 1) / u) * C ≤ ε / 2 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hu.1) hC.le
  have hp := hlimit (d.middleMean X u) (d.middleMean_nonneg X u)
    (hmeans d.factors.primeColor u hu)
  rw [phaseCorrelation_periodMean_single_phase f ht ξ hphase] at hp
  have he : ‖d.modelKernelSum X u (Icc 1 (scaledCollisionCutoff t X))
      (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      WeightedPoisson.periodicKernelSum Fin.val (d.middleMean X u) (d.middleMean_nonneg X u)
        (phaseCorrelation f t M) (L₀ X) (scaledCollisionCutoff t X)‖ ≤ ε / 2 :=
    herror.trans hbound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hp).trans_eq (by ring))

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.model_kernel_sum_period_error
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.model_kernel_sum_classes_uniform
