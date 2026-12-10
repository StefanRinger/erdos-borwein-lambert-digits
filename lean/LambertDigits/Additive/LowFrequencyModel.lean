import LambertDigits.Additive.Model.TameGlobalException
import LambertDigits.Additive.FourierPairs
import LambertDigits.Collision.LowFrequencyPlusModel

/-!
# Finite low-frequency comparison for additive functions

On the common omega event, the actual f-kernel sum is compared with the
unchanged middle-prime difference. The remainder has magnitude at most
C*w. The profile grid sum and two-Poisson model use the existing general
theorems; their independence is not transferred to the arithmetic remainder.
-/

noncomputable section
open Finset LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- Arbitrary bounded tests on the actual common good set.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency model. -/
theorem sources_mean_global_omega_comparison {X u M : ℝ} (hu : 0 < u)
    (F G : ℕ → ℂ) (B : ℕ → ℝ)
    (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (hB : ∀ n, 0 ≤ B n)
    (hgood : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u, globalOmegaGood X u n → ‖F n - G n‖ ≤ B n) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u + 2 * M * globalOmegaException X u := by
  calc
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n - G n‖) / u :=
      sources_mean_difference_norm_le hu F G
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
        (B n + 2 * M * (if globalOmegaGood X u n then (0 : ℝ) else 1))) / u := by
      apply div_le_div_of_nonneg_right _ hu.le
      apply Finset.sum_le_sum
      intro n hn
      by_cases hg : globalOmegaGood X u n
      · simpa only [if_pos hg, mul_zero, add_zero] using hgood n hn hg
      · rw [if_neg hg, mul_one]
        have hh := (norm_sub_le (F n) (G n)).trans (add_le_add (hF n) (hG n))
        linarith [hB n]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, global_omega_bad_indicator_sum]
      change ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) +
        2 * M * ((globalOmegaBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ)) / u =
          (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u +
            2 * M * (((globalOmegaBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u)
      ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency model. -/
theorem deep_plus_contribution_f_eq_sum_sources_mean (f : ℕ → ℕ) (X u : ℝ) :
    deepPlusContributionF f X u = ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      sourcesMean u (fun n => kernel (L₀ X) (plusDefectF f n b : ℝ)) := by
  unfold deepPlusContributionF sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← Finset.sum_div]
  ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency model. -/
private theorem positiveGaps_card_f (X : ℝ) : (Icc 1 (LambertDigits.Collision.H X)).card = LambertDigits.Collision.H X := by
  simp only [Nat.card_Icc, Nat.add_sub_cancel]

/-- The pointwise remainder envelope contributes C*w; the exceptional set
contributes twice the kernel norm. Paper: thm:additive-shift
(Theorem 4.1(ii)), reused low-frequency model. -/
theorem plus_kernel_sources_f_remainder_replacement {f : ℕ → ℕ} (hf : Class f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u M A : ℝ} {b : ℕ} (hu : 0 < u) (hb : b ≤ LambertDigits.Collision.H X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (C : ℝ) * (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖sourcesMean u (fun n => kernel (L₀ X) (plusDefectF f n b : ℝ)) -
      sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b))‖ ≤
        A * (plusProfileSourcesMean X u (L₀ X) b).re + 2 * M * globalOmegaException X u := by
  have hh := sources_mean_global_omega_comparison (X := X) hu
    (fun n => kernel (L₀ X) (plusDefectF f n b : ℝ))
    (fun n => kernel (L₀ X) (meanPlusDefect X u n b))
    (fun n => A * gridProfile (L₀ X) (meanPlusDefect X u n b))
    (fun n => hK _) (fun n => hK _)
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hg
      have hnpos : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
      rw [plus_defect_f_cast, f_plus_difference_on_global_omega_good hf hC hnpos hg hb]
      exact hshift _ _ (restDelta_f_abs_le f C X u n b))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (meanPlusDefect X u n b)) / u =
        A * (plusProfileSourcesMean X u (L₀ X) b).re := by
    rw [plusProfileSourcesMean, sources_mean_of_real_re, ← Finset.mul_sum]
    ring
  rwa [he] at hh

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency model. -/
theorem deep_plus_contribution_f_mean_le {f : ℕ → ℕ} (hf : Class f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u M A : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (C : ℝ) * (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖deepPlusContributionF f X u - middlePlusKernelContribution X u‖ ≤
      A * meanPlusProfileSum X u (L₀ X) +
        2 * M * (LambertDigits.Collision.H X : ℝ) * globalOmegaException X u := by
  rw [deep_plus_contribution_f_eq_sum_sources_mean, middlePlusKernelContribution,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
        ‖sourcesMean u (fun n => kernel (L₀ X) (plusDefectF f n b : ℝ)) -
          sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
        (A * (plusProfileSourcesMean X u (L₀ X) b).re +
          2 * M * globalOmegaException X u) := by
      apply Finset.sum_le_sum
      intro b hb
      exact plus_kernel_sources_f_remainder_replacement hf hC hu (Finset.mem_Icc.mp hb).2 hA hK hshift
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, positiveGaps_card_f, meanPlusProfileSum]
      ring

/-- The mean Poisson comparison is unchanged; only the actual remainder
depends on f. Paper: thm:additive-shift (Theorem 4.1(ii)),
reused low-frequency model. -/
theorem deep_plus_contribution_f_poisson_le {f : ℕ → ℕ} (hf : Class f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u mu M A ε : ℝ} (hu : 0 < u) (hmu : 0 ≤ mu) (hL : 1 ≤ L₀ X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (C : ℝ) * (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x)
    (hProfil : ∀ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ‖plusProfileSourcesMean X u (L₀ X) b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b)))‖ ≤ ε)
    (hModell : ∀ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
        poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ M * ε) :
    ‖deepPlusContributionF f X u - ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤
        A * (3 * L₀ X + (LambertDigits.Collision.H X : ℝ) * ε) +
          2 * M * (LambertDigits.Collision.H X : ℝ) * globalOmegaException X u +
            (LambertDigits.Collision.H X : ℝ) * (M * ε) := by
  have hRest := deep_plus_contribution_f_mean_le hf hC hu hA hK hshift
  have hPoi := middle_plus_kernel_contribution_model_le hModell
  have hProf := mean_plus_profile_sum_le hmu hL hProfil
  calc
    _ ≤ ‖deepPlusContributionF f X u - middlePlusKernelContribution X u‖ +
        ‖middlePlusKernelContribution X u - ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
          poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (A * meanPlusProfileSum X u (L₀ X) +
        2 * M * (LambertDigits.Collision.H X : ℝ) * globalOmegaException X u) +
          (LambertDigits.Collision.H X : ℝ) * (M * ε) := add_le_add hRest hPoi
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl

#print axioms sources_mean_global_omega_comparison
#print axioms plus_kernel_sources_f_remainder_replacement
#print axioms deep_plus_contribution_f_mean_le
#check @deep_plus_contribution_f_poisson_le
#print axioms deep_plus_contribution_f_poisson_le

end LambertDigits.Additive.Model
