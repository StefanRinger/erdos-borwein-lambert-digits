import LambertDigits.Collision.PeriodicPoissonLimit

/-!
# The periodic Poisson kernel on the divided collision window

For the proxy `n-t*ω(n)`, the source gap is `t*b` while the prescribed
omega difference is `b`. The relative collision window is therefore
`H(X)/t`. The kernel estimates apply to arbitrary truncation lengths;
here their hypotheses are proved on this literal divided window.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary
open LambertDigits.Collision

def scaledCollisionCutoff (t : ℕ) (X : ℝ) : ℕ := H X / t

/-- Integer division loses at most a factor of two once the numerator is
at least the positive denominator. -/
theorem natCast_div_half_lower {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) :
    (n : ℝ) / (2 * (t : ℝ)) ≤ (n / t : ℕ) := by
  have hq : 0 < n / t := Nat.div_pos htn ht
  have hrem := Nat.mod_lt n ht
  have heq := Nat.div_add_mod n t
  have hmul : t ≤ (n / t) * t := by nlinarith
  have hn : n ≤ (n / t) * (2 * t) := by nlinarith
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mpr
  exact_mod_cast hn

theorem scaledCollisionCutoff_eventually_bounds {t : ℕ} (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ scaledCollisionCutoff t X ∧
      (H X : ℝ) / (2 * (t : ℝ)) ≤ scaledCollisionCutoff t X ∧
      lambda X ^ (2 : ℕ) / (2 * (t : ℝ)) ≤ scaledCollisionCutoff t X := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop (max 1 (t : ℝ))] with X hlam
  have hlam1 : 1 ≤ lambda X := (le_max_left _ _).trans hlam
  have hlamt : (t : ℝ) ≤ lambda X := (le_max_right _ _).trans hlam
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have htH : t ≤ H X := by
    apply Nat.cast_le.mp (show (t : ℝ) ≤ H X from ?_)
    nlinarith
  have hlower := natCast_div_half_lower ht htH
  refine ⟨Nat.div_pos htH ht, hlower, ?_⟩
  exact (div_le_div_of_nonneg_right hH (by positivity)).trans hlower

theorem L₀_div_scaledCollisionCutoff_tendsto {t : ℕ} (ht : 0 < t) :
    Tendsto (fun X => L₀ X / (scaledCollisionCutoff t X : ℝ)) atTop (𝓝 0) := by
  have hlim := L₀_div_H_tendsto.const_mul (2 * (t : ℝ))
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [L₀_tendsto.eventually_ge_atTop 0] with X hL
    exact div_nonneg hL (Nat.cast_nonneg _)
  · filter_upwards [scaledCollisionCutoff_eventually_bounds ht,
      lambda_tendsto.eventually_ge_atTop 1, L₀_tendsto.eventually_ge_atTop 0]
      with X hK hlam hL
    have htr : (0 : ℝ) < t := by exact_mod_cast ht
    have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
    have hH0 : (0 : ℝ) < H X := by nlinarith
    calc
      _ ≤ L₀ X / ((H X : ℝ) / (2 * (t : ℝ))) :=
        div_le_div_of_nonneg_left hL (div_pos hH0 (by positivity)) hK.2.1
      _ = (2 * (t : ℝ)) * (L₀ X / (H X : ℝ)) := by field_simp <;> ring

/-- The actual Poisson difference tail on the divided collision window.
The constant is explicit; `t` is fixed before the scale limit. -/
theorem poisson_difference_tail_scaled_le {t : ℕ} (ht : 0 < t) {X μ : ℝ}
    (hlam : 1 ≤ lambda X) (hμ : 0 ≤ μ) (hμup : μ ≤ 2 * lambda X)
    (hK : lambda X ^ (2 : ℕ) / (2 * (t : ℝ)) ≤ scaledCollisionCutoff t X) :
    poissonDifferenceTail μ ((scaledCollisionCutoff t X : ℝ) / 2) ≤
      64 * (t : ℝ) ^ (2 : ℕ) / lambda X ^ (3 : ℕ) := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hlam0 : 0 < lambda X := by linarith
  have hsmall : 0 < lambda X ^ (2 : ℕ) / (2 * (t : ℝ)) := by positivity
  have hK0 : (0 : ℝ) < scaledCollisionCutoff t X := hsmall.trans_le hK
  have hsq : (lambda X ^ (2 : ℕ) / (2 * (t : ℝ))) ^ (2 : ℕ) ≤
      (scaledCollisionCutoff t X : ℝ) ^ (2 : ℕ) := by gcongr
  calc
    _ ≤ 8 * μ / (scaledCollisionCutoff t X : ℝ) ^ (2 : ℕ) :=
      poisson_difference_tail_half_le hμ hK0
    _ ≤ 8 * (2 * lambda X) / (scaledCollisionCutoff t X : ℝ) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ 8 * (2 * lambda X) /
        (lambda X ^ (2 : ℕ) / (2 * (t : ℝ))) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hsmall 2) hsq
    _ = _ := by field_simp <;> ring

theorem scaledPoissonTailRate_tendsto (t : ℕ) :
    Tendsto (fun X => 64 * (t : ℝ) ^ (2 : ℕ) / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)

/-- The ordered periodic kernel limit on the literal `H/t` range. -/
theorem poisson_periodic_symmetric_kernel_sum_scaled_uniform {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
        (periodicKernelSymmetricSum A (L₀ X) (scaledCollisionCutoff t X)) -
          periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := periodicKernelSymmetricSum_norm_bound
  obtain ⟨C, hC, hcentral⟩ := periodicKernelSymmetricSum_truncation_bound
  let m : ℂ := periodicWeightMean q A
  have htotal : Tendsto (fun X => C * (L₀ X / (scaledCollisionCutoff t X : ℝ)) +
      (B + ‖m‖) * (64 * (t : ℝ) ^ (2 : ℕ) / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (L₀_div_scaledCollisionCutoff_tendsto ht |>.const_mul C).add
        (scaledPoissonTailRate_tendsto t |>.const_mul (B + ‖m‖))
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    L₀_tendsto.eventually_ge_atTop (2 * (q : ℝ)), scaledCollisionCutoff_eventually_bounds ht,
    two_shift_mean_uniform_le_two_lambda, htotal.eventually (ge_mem_nhds hε)]
    with X hlam hL hK hμup herror
  intro u hu
  let μ : ℝ := ModelImport.mean (twoShiftPrimeWindow X u)
  have hμ : 0 ≤ μ := ModelImport.mean_nonneg _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 1 ≤ L₀ X := by linarith
  have htail := poisson_difference_tail_scaled_le ht hlam hμ (hμup u hu) hK.2.2
  have hs := poisson_periodicKernelSymmetricSum_error hμ (by positivity) hB.le A m
    (hglobal (L₀ X) hL1 (scaledCollisionCutoff t X) A hA)
    (hcentral q hq (L₀ X) hL (scaledCollisionCutoff t X) hK.1 A hper hA)
  refine hs.trans (le_trans ?_ herror)
  calc
    _ ≤ C * L₀ X / (scaledCollisionCutoff t X : ℝ) +
        (B + ‖m‖) * (64 * (t : ℝ) ^ (2 : ℕ) / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg _)))
    _ = _ := by ring

/-- The positive unordered kernel sum has half the period mean, uniformly
on every inner scale, with the source-gap factor handled by `H/t`. -/
theorem periodic_poisson_kernel_sum_scaled_uniform {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (A : ℤ → ℂ)
    (hper : Function.Periodic A (q : ℤ)) (hA : ∀ b, ‖A b‖ ≤ 1)
    (heven : ∀ b, A (-b) = A b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖periodicPoissonKernelSum A (ModelImport.mean (twoShiftPrimeWindow X u))
        (L₀ X) (scaledCollisionCutoff t X) - periodicWeightMean q A / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  filter_upwards [poisson_periodic_symmetric_kernel_sum_scaled_uniform ht hq A hper hA ε hε,
    hzero.eventually (ge_mem_nhds hε), L₀_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro u hu
  have hμ := ModelImport.mean_nonneg (twoShiftPrimeWindow X u)
  have hz : ‖A 0 * poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
      (fun J => kernel (L₀ X) J)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
          (fun J => kernel (L₀ X) J)‖ :=
        mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ C / L₀ X := norm_poisson_difference_mean_le hμ _ (fun J => hkernel (L₀ X) hL J)
      _ ≤ ε := hnull
  have hh := periodic_poisson_kernel_sum_half_bound hμ hL A hA heven
    (periodicWeightMean q A) (hsym u hu) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

#print axioms natCast_div_half_lower
#print axioms L₀_div_scaledCollisionCutoff_tendsto
#print axioms poisson_difference_tail_scaled_le
#print axioms periodic_poisson_kernel_sum_scaled_uniform

end LambertDigits.Binary
