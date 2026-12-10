import LambertDigits.NumberFields.Binary.Law.PeriodicKernel
import LambertDigits.NumberFields.Binary.Law.PoissonTail
import LambertDigits.Collision.PeriodicKernelNorm

/-! # The uniform half-period kernel for all weighted prime classes

the pair constant is unchanged. The proof uses
only the actual full source symmetry, total class mass and second moment.
-/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

/-- Central and global deterministic kernel estimates pass through the true weighted law. -/
theorem periodicKernel_error (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {L a B : ℝ} {K : ℕ} (ha : 0 ≤ a) (hB : 0 ≤ B) (A : ℤ → ℂ) (m : ℂ)
    (hglobal : ∀ J, ‖periodicKernelSymmetricSum A L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / 2 →
      ‖periodicKernelSymmetricSum A L K J - m‖ ≤ a) :
    ‖mean w μ hμ (periodicKernelSymmetricSum A L K) - m‖ ≤
      a + (B + ‖m‖) * tail w μ hμ ((K : ℝ) / 2) := by
  have hsub := mean_sub w μ hμ (periodicKernelSymmetricSum A L K) (fun _ => m)
    (M := max B ‖m‖) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => le_max_right B ‖m‖)
  rw [mean_const w μ hμ] at hsub
  rw [hsub]
  apply mean_two_bounds w μ hμ ha (add_nonneg hB (norm_nonneg m)) _ _ hcentral
  intro J
  exact (norm_sub_le _ _).trans (add_le_add (hglobal J) le_rfl)

/-- Universal mean bound: a common threshold for all μ in `[0,2λ]`;
the lattice average contains no factor κ₀. -/
theorem periodicKernel_uniform (w : ι → ℕ) {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i), (∑ i, μ i) ≤ 2 * lambda X →
      ‖mean w μ hμ
        (periodicKernelSymmetricSum A (L₀ X) (scaledCollisionCutoff t X)) -
          periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := periodicKernelSymmetricSum_norm_bound
  obtain ⟨C, hC, hcentral⟩ := periodicKernelSymmetricSum_truncation_bound
  let m : ℂ := periodicWeightMean q A
  have hrate : Tendsto (fun X => C * (L₀ X / (scaledCollisionCutoff t X : ℝ)) +
      (B + ‖m‖) * (scaledTailRate w t X))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (L₀_div_scaledCollisionCutoff_tendsto ht |>.const_mul C).add
        (scaledTailRate_tendsto w t |>.const_mul (B + ‖m‖))
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop (2 * (q : ℝ)),
    scaledCollisionCutoff_eventually_bounds ht,
    hrate.eventually (ge_mem_nhds hε)] with X hlam hL hK herror
  intro μ hμ hμup
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 1 ≤ L₀ X := by linarith
  have htail := tail_scaled_le w μ hμ ht hlam hμup hK.2.2
  have hfinite := periodicKernel_error w μ hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL1 (scaledCollisionCutoff t X) A hA)
    (hcentral q hq (L₀ X) hL (scaledCollisionCutoff t X) hK.1 A hper hA)
  refine hfinite.trans (le_trans ?_ herror)
  simpa only [mul_div_assoc] using
    add_le_add (le_refl (C * L₀ X / (scaledCollisionCutoff t X : ℝ)))
      (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg m)))

/-- Unordered positive distances: the same half-period average. -/
theorem periodicKernel_half_uniform (w : ι → ℕ) {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i), (∑ i, μ i) ≤ 2 * lambda X →
      ‖periodicKernelSum w μ hμ A (L₀ X) (scaledCollisionCutoff t X) -
        periodicWeightMean q A / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [periodicKernel_uniform w ht hq A hper hA ε hε,
    hzero.eventually (ge_mem_nhds hε), L₀_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro μ hμ hμup
  have hz : ‖A 0 * mean w μ hμ (fun J => kernel (L₀ X) J)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖mean w μ hμ (fun J => kernel (L₀ X) J)‖ :=
        mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ C / L₀ X := norm_mean_le w μ hμ _
        (fun J => hkernel (L₀ X) hL J)
      _ ≤ ε := hnull
  have hh := periodicKernelSum_half_bound w μ hμ hL A hA heven
    (periodicWeightMean q A) (hsym μ hμ hμup) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

#print axioms periodicKernel_uniform
#print axioms periodicKernel_half_uniform
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
