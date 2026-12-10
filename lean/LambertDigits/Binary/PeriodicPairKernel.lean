import LambertDigits.Binary.ScaledPoissonKernel
import LambertDigits.Binary.FiniteAutocorrelationConnection
import LambertDigits.Binary.ProxyCollisionKernel
import LambertDigits.Collision.PeriodicMean
import LambertDigits.Collision.PoissonWeights

/-!
# The actual periodic source pair mean in the divided collision kernel

Finite labels include their original source phase. Their periodic pair
autocorrelation has mean `t * δ²`. The actual dyadic source mean differs
from this periodic mean by `O(period/u)`, uniformly in the pair distance.
The absolute Poisson kernel mass is bounded, so summing this error does
not lose the number of distances. This closes the low-frequency model
calculation on the literal range `1 ≤ b ≤ H(X)/t`.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.PeriodicPairKernel
open LambertDigits.Collision LambertDigits.Binary.FiniteAutocorrelation LambertDigits.Binary.ProxyCollisionKernel

theorem periodic_zero_one_mean_error (f : ℕ → ℝ) {Q : ℕ} (hQ : 0 < Q)
    (hper : Function.Periodic f Q) (hf : ∀ n, f n = 0 ∨ f n = 1)
    {u : ℝ} (hu : 1 ≤ u) :
    |(∑ n ∈ sample u, f n) / u - residueAverage Q f| ≤
      (2 * (Q : ℝ) + 1) / u := by
  let P : ℕ → Prop := fun n => f n = 1
  have hP : Function.Periodic P Q := by
    intro n
    simp only [P, hper n]
  have hi (n : ℕ) : (if P n then (1 : ℝ) else 0) = f n := by
    rcases hf n with hn | hn <;> simp [P, hn]
  have hcount : (Nat.count (fun n => P (n + 1)) Q : ℝ) =
      ∑ n ∈ range Q, f (n + 1) := by
    calc
      _ = ∑ n ∈ range Q, if P (n + 1) then (1 : ℝ) else 0 := by
        rw [sum_boole, Nat.count_eq_card_filter_range]
      _ = _ := sum_congr rfl (fun n _ => hi (n + 1))
  have hh := dyadic_periodic_mean_error P hQ hP hu
  simp_rw [hi] at hh
  rw [hcount, sum_periodic_block Q f hper 1] at hh
  exact hh

theorem periodic_pair_sources_mean_error {t M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (ht : 0 < t) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (b : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ‖sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      phaseCorrelation f t M b‖ ≤ (2 * (t * M : ℕ) + 1) / u := by
  let F : ℕ → ℝ := fun n => f n * f (n + t * b)
  have hFper : Function.Periodic F (t * M) := by
    intro n
    dsimp [F]
    rw [hper n]
    congr 1
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hper (n + t * b)
  have hF : ∀ n, F n = 0 ∨ F n = 1 := by
    intro n
    rcases hf n with h₁ | h₁ <;> rcases hf (n + t * b) with h₂ | h₂ <;>
      simp [F, h₁, h₂]
  have hh := periodic_zero_one_mean_error F
    (Nat.mul_pos ht (Nat.pos_of_ne_zero (NeZero.ne M))) hFper hF hu
  have he : sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) =
      ((∑ n ∈ sample u, F n) / u : ℝ) := by
    unfold sourcesMean
    push_cast
    simp only [F, Complex.ofReal_mul]
  rw [he, phaseCorrelation, Int.cast_natCast, phaseCorrelation_nat_sourceMean f hper,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hh

theorem modelKernelSum_periodic_error {t M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (ht : 0 < t) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X u C : ℝ} (hu : 1 ≤ u)
    (S : Finset ℕ)
    (hC : (∑ b ∈ S, ‖poissonDifferenceMean
      (ModelImport.mean (twoShiftPrimeWindow X u))
      (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖) ≤ C) :
    ‖modelKernelSum X u S (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      ∑ b ∈ S, phaseCorrelation f t M b * poissonDifferenceMean
        (ModelImport.mean (twoShiftPrimeWindow X u))
        (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ ≤
      ((2 * (t * M : ℕ) + 1) / u) * C := by
  let A : ℝ := (2 * (t * M : ℕ) + 1) / u
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold modelKernelSum modelKernelMean
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖sourcesMean u (fun n => (f n : ℂ) * (f (n + t * b) : ℂ)) *
          poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
            (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ))) -
        phaseCorrelation f t M b *
          poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
            (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, A * ‖poissonDifferenceMean
          (ModelImport.mean (twoShiftPrimeWindow X u))
          (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))‖ := by
      apply sum_le_sum
      intro b hb
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (periodic_pair_sources_mean_error f ht hper hf b hu)
        (norm_nonneg _)
    _ ≤ A * C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hC hA

/-- Uniform low-frequency model limit for one actual finite source class,
including its original phase. The density is normalized over all sources. -/
theorem modelKernelSum_single_phase_uniform {t M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (ht : 0 < t) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖modelKernelSum X u (Icc 1 (scaledCollisionCutoff t X))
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
    periodic_poisson_kernel_sum_scaled_uniform ht (Nat.pos_of_ne_zero (NeZero.ne M))
      (phaseCorrelation f t M) (phaseCorrelation_periodic f)
      (phaseCorrelation_norm_le_one f ht hf0 hf1) (phaseCorrelation_even f) (ε / 2) hhalf]
    with X hsqrt hL hsmall hlimit
  intro u hu
  have hue : 1 ≤ u := hsqrt.trans hu.1
  have herror := modelKernelSum_periodic_error f ht hper hf hue
    (Icc 1 (scaledCollisionCutoff t X))
    (hweights _ (ModelImport.mean_nonneg _) _ hL _)
  have hbound : ((2 * (t * M : ℕ) + 1) / u) * C ≤ ε / 2 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hu.1) hC.le
  have hp := hlimit u hu
  rw [phaseCorrelation_periodMean_single_phase f ht ξ hphase] at hp
  have he : ‖modelKernelSum X u (Icc 1 (scaledCollisionCutoff t X))
      (fun b n => (f n : ℂ) * (f (n + t * b) : ℂ)) -
      periodicPoissonKernelSum (phaseCorrelation f t M)
        (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X)
        (scaledCollisionCutoff t X)‖ ≤ ε / 2 := herror.trans hbound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hp).trans_eq (by ring))

#print axioms periodic_pair_sources_mean_error
#print axioms modelKernelSum_single_phase_uniform

end LambertDigits.Binary.PeriodicPairKernel
