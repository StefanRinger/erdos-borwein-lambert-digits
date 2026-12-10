import LambertDigits.Additive.ScaledPeriodicPoissonIdentity

/-! # The uniform fixed-period Poisson limit for a constant prime value -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual second Poisson moment controls the smaller central window
`H/(2*c)`, uniformly over the genuine two-offset prime windows. -/
theorem scaledPoissonTailRate {c : ℕ} (hc : 0 < c) {X μ M : ℝ}
    (hlam : 1 ≤ lambda X) (hM : 0 ≤ M) (hμ : 0 ≤ μ) (hμM : μ ≤ M * lambda X) :
    poissonDifferenceTail μ ((H X : ℝ) / (2 * c)) ≤
      8 * (c : ℝ) ^ 2 * M / lambda X ^ (3 : ℕ) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hlam0 : 0 < lambda X := by linarith
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hH0 : (0 : ℝ) < H X := (sq_pos_of_pos hlam0).trans_le hH
  have hHsq : lambda X ^ (4 : ℕ) ≤ (H X : ℝ) ^ (2 : ℕ) := by
    calc
      lambda X ^ (4 : ℕ) = (lambda X ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ 2 * μ / ((H X : ℝ) / (2 * c)) ^ (2 : ℕ) :=
      poisson_difference_tail_le hμ (div_pos hH0 (by positivity))
    _ = 8 * (c : ℝ) ^ 2 * μ / (H X : ℝ) ^ (2 : ℕ) := by
      field_simp
      <;> ring
    _ ≤ 8 * (c : ℝ) ^ 2 * (M * lambda X) / (H X : ℝ) ^ (2 : ℕ) := by
      gcongr
    _ ≤ 8 * (c : ℝ) ^ 2 * (M * lambda X) / lambda X ^ (4 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam0 4) hHsq
    _ = _ := by field_simp <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The fixed dilation changes only the constant in the existing vanishing
Poisson-tail rate. -/
theorem scaledPoissonTailRateTendsto (c : ℕ) (M : ℝ) :
    Tendsto (fun X => 8 * (c : ℝ) ^ 2 * M / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A bounded symmetric test is averaged under the actual Poisson law;
only its genuine central-complement probability is lost. -/
theorem scaledPeriodicPoissonError (c : ℕ) {μ L a B : ℝ} {K : ℕ}
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hB : 0 ≤ B) (A : ℤ → ℂ) (m : ℂ)
    (hglobal : ∀ J, ‖scaledPeriodicKernelSum c A L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / (2 * c) →
      ‖scaledPeriodicKernelSum c A L K J - m‖ ≤ a) :
    ‖poissonDifferenceMean μ (scaledPeriodicKernelSum c A L K) - m‖ ≤
      a + (B + ‖m‖) * poissonDifferenceTail μ ((K : ℝ) / (2 * c)) := by
  have hsub := poisson_difference_mean_sub hμ (scaledPeriodicKernelSum c A L K) (fun _ => m)
    (M := max B ‖m‖) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => le_max_right B ‖m‖)
  rw [poisson_difference_mean_const hμ m] at hsub
  rw [hsub]
  apply poisson_difference_mean_two_bounds hμ ha (add_nonneg hB (norm_nonneg m)) _ _ hcentral
  intro J
  exact (norm_sub_le _ _).trans (add_le_add (hglobal J) le_rfl)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
For each fixed period, the genuine symmetric Poisson sum converges on
every real scale to `c` times that period mean. -/
theorem scaledPeriodicSymmetricPoissonUniform {c q : ℕ} (hc : 0 < c) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
        (scaledPeriodicKernelSum c A (L₀ X) (H X)) -
          (c : ℂ) * periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := scaledPeriodicKernelSumNormBound hc
  obtain ⟨C, hC, hcentral⟩ := scaledPeriodicKernelSumCentralBound hc
  let m : ℂ := (c : ℂ) * periodicWeightMean q A
  have htailRate : Tendsto (fun X => (B + ‖m‖) *
      (8 * (c : ℝ) ^ 2 * 2 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (scaledPoissonTailRateTendsto c 2).const_mul (B + ‖m‖)
  have htotal : Tendsto (fun X => C * (L₀ X / (H X : ℝ)) +
      (B + ‖m‖) * (8 * (c : ℝ) ^ 2 * 2 / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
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
  have htail := scaledPoissonTailRate hc hlam (by norm_num : (0 : ℝ) ≤ 2)
    hμ (hμup u hu)
  have hs := scaledPeriodicPoissonError c hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL1 (H X) A hA)
    (hcentral q hq (L₀ X) hL (H X) hK A hper hA)
  refine hs.trans (le_trans ?_ herror)
  calc
    C * L₀ X / (H X : ℝ) + (B + ‖m‖) * poissonDifferenceTail μ ((H X : ℝ) / (2 * c)) ≤
        C * L₀ X / (H X : ℝ) + (B + ‖m‖) *
          (8 * (c : ℝ) ^ 2 * 2 / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg _)))
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The positive unordered sum has limit `(c/2)` times the fixed period
mean. The null term is removed before halving, with no atom left over. -/
theorem scaledPeriodicPoissonUniform {c q : ℕ} (hc : 0 < c) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖scaledPeriodicPoissonSum c A (ModelImport.mean (twoShiftPrimeWindow X u))
        (L₀ X) (H X) - ((c : ℂ) * periodicWeightMean q A) / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [scaledPeriodicSymmetricPoissonUniform hc hq A hper hA ε hε,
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
  have hh := scaledPeriodicPoissonHalfBound c hμ hL A hA heven
    ((c : ℂ) * periodicWeightMean q A) (hsym u hu) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

end LambertDigits.Additive
