import LambertDigits.Partial.RationalPeriodicKernel
import LambertDigits.NumberFields.Galois.LowFrequencyModel

/-!
# Uniform rational periodic Poisson limits

The original rational slope and actual active mean are retained. The active Poisson mean is not
replaced by the full prime mean: all limits are first proved uniformly
for every `0 ≤ μ ≤ 2λ` and only then specialized to the actual active set.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:res-collision-upper (Proposition 3.4), the Poisson
complement of the actual rational central window is negligible. -/
theorem rationalPoissonTailRate {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {X μ : ℝ} (hlam : 1 ≤ lambda X) (hμ : 0 ≤ μ) (hμup : μ ≤ 2 * lambda X) :
    poissonDifferenceTail μ (((r : ℝ) / t) * H X / 2) ≤
      (16 / ((r : ℝ) / t) ^ 2) / lambda X ^ (3 : ℕ) := by
  let α : ℝ := (r : ℝ) / t
  have hα : 0 < α := by dsimp [α]; positivity
  have hlam0 : 0 < lambda X := by linarith
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hH0 : (0 : ℝ) < H X := (sq_pos_of_pos hlam0).trans_le hH
  have hHsq : lambda X ^ (4 : ℕ) ≤ (H X : ℝ) ^ (2 : ℕ) := by
    calc
      lambda X ^ (4 : ℕ) = (lambda X ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ _ := by gcongr
  change poissonDifferenceTail μ (α * H X / 2) ≤ (16 / α ^ 2) / lambda X ^ (3 : ℕ)
  calc
    _ ≤ 8 * μ / (α * H X) ^ (2 : ℕ) :=
      poisson_difference_tail_half_le hμ (by positivity)
    _ = (8 / α ^ 2) * μ / (H X : ℝ) ^ (2 : ℕ) := by field_simp <;> ring
    _ ≤ (8 / α ^ 2) * (2 * lambda X) / (H X : ℝ) ^ (2 : ℕ) := by gcongr
    _ ≤ (8 / α ^ 2) * (2 * lambda X) / lambda X ^ (4 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam0 4) hHsq
    _ = _ := by field_simp <;> ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), averaging a
bounded signed rational kernel uses only its central bound and the genuine
Poisson second-moment tail. -/
theorem rationalPeriodicPoissonError (r t : ℕ) {μ L a B : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hB : 0 ≤ B) (A : ℤ → ℂ) (m : ℂ)
    (hglobal : ∀ J, ‖rationalSymmetricKernelSum r t A L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ ((r : ℝ) / t) * K / 2 →
      ‖rationalSymmetricKernelSum r t A L K J - m‖ ≤ a) :
    ‖poissonDifferenceMean μ (rationalSymmetricKernelSum r t A L K) - m‖ ≤
      a + (B + ‖m‖) * poissonDifferenceTail μ (((r : ℝ) / t) * K / 2) := by
  have hsub := poisson_difference_mean_sub hμ
    (rationalSymmetricKernelSum r t A L K) (fun _ => m)
    (M := max B ‖m‖) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => le_max_right B ‖m‖)
  rw [poisson_difference_mean_const hμ m] at hsub
  rw [hsub]
  apply poisson_difference_mean_two_bounds hμ ha (add_nonneg hB (norm_nonneg m)) _ _ hcentral
  intro J
  exact (norm_sub_le _ _).trans (add_le_add (hglobal J) le_rfl)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), common proof of
prop:res-collision-upper (Proposition 3.4). The signed periodic rational
kernel converges uniformly over all active means to t/r times its period mean.
-/
theorem rationalPeriodicSymmetricPoissonUniform {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      ‖poissonDifferenceMean μ (rationalSymmetricKernelSum r t A (L₀ X) (H X)) -
        ((t : ℂ) / r) * periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := rationalSymmetricKernelNormBound hr ht
  obtain ⟨C, hC, hcentral⟩ := rationalSymmetricKernelCentralBound hr ht
  let m : ℂ := ((t : ℂ) / r) * periodicWeightMean q A
  let tailC : ℝ := 16 / ((r : ℝ) / t) ^ 2
  have htailRate : Tendsto (fun X => (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun X => tailC / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)
    simpa only [mul_zero] using hbase.const_mul (B + ‖m‖)
  have htotal : Tendsto (fun X => C * (L₀ X / (H X : ℝ)) +
      (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (L₀_div_H_tendsto.const_mul C).add htailRate
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop (2 * ((r : ℝ) * q / t)),
    htotal.eventually (ge_mem_nhds hε)] with X hlam hL hgrid herror
  intro μ hμ hμup
  have hKcast : (1 : ℝ) ≤ H X :=
    (one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans (Nat.le_ceil _)
  have hK : 1 ≤ H X := by exact_mod_cast hKcast
  have htail := rationalPoissonTailRate hr ht hlam hμ hμup
  have hs := rationalPeriodicPoissonError r t hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL (H X) A hA)
    (hcentral q hq (L₀ X) hL hgrid (H X) hK A hper hA)
  refine hs.trans (le_trans ?_ herror)
  calc
    C * L₀ X / (H X : ℝ) + (B + ‖m‖) *
        poissonDifferenceTail μ (((r : ℝ) / t) * H X / 2) ≤
      C * L₀ X / (H X : ℝ) + (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg _)))
    _ = _ := by ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), common proof of
prop:res-collision-upper (Proposition 3.4). The positive unordered
rational model has limit t/(2r) times the fixed period mean.
-/
theorem rationalPeriodicPositivePoissonUniform {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * lambda X →
      ‖rationalPositiveKernelSum r t A μ (L₀ X) (H X) -
        (((t : ℂ) / r) * periodicWeightMean q A) / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [rationalPeriodicSymmetricPoissonUniform hr ht hq A hper hA ε hε,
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
  have hh := rationalKernelHalvingBound r t hμ hL A hA heven
    (((t : ℂ) / r) * periodicWeightMean q A) (hsym μ hμ hμup) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

/-- Paper: thm:res-partial (Theorem 3.19(ii)), literal active mean
specialization of the rational positive periodic model limit.
-/
theorem rationalActivePeriodicModelUniform {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖rationalPositiveKernelSum r t A (activeTwoMean P₀ X u) (L₀ X) (H X) -
        (((t : ℂ) / r) * periodicWeightMean q A) / 2‖ ≤ ε := by
  filter_upwards [rationalPeriodicPositivePoissonUniform hr ht hq A hper hA heven ε hε,
    active_two_mean_uniform_le_two_lambda] with X hkernel hμ
  intro P₀ u hu
  exact hkernel _ (active_two_mean_nonneg P₀ X u) (hμ P₀ u hu)

end LambertDigits.Partial
