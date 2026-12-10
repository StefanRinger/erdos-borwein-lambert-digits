import LambertDigits.Additive.LowFrequencyModel
import LambertDigits.Collision.LowFrequencyRates
import LambertDigits.Collision.PoissonKernelBound
import LambertDigits.Sieve.Endpoints

/-! # Low-frequency convergence from the established sieve model

The uniform model coupling comes from LambertDigits.Sieve.model_lemma26_uniform.
For fixed C, the remainder width C*w is eventually smaller than L0.
The four error terms consist of existing vanishing rates.
The endpoint has no open model contract and no literature import.
-/

noncomputable section
open Finset Filter LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
def lowModelErrorF (C : ℕ) (CK CR X : ℝ) : ℝ :=
  (3 * CR * (C : ℝ)) * ((w X : ℝ) / L₀ X) +
    ((CR * (C : ℝ)) * ((w X : ℝ) / (L₀ X) ^ 2)) * modelSumsRate X +
    (CK / L₀ X) * modelSumsRate X +
    (2 * CK) * ((LambertDigits.Collision.H X : ℝ) * tauGlobalBeta X / L₀ X)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
theorem low_model_error_f_tendsto (C : ℕ) (CK CR : ℝ) :
    Tendsto (lowModelErrorF C CK CR) atTop (𝓝 0) := by
  have h1 := w_div_L₀_tendsto.const_mul (3 * CR * (C : ℝ))
  have h2 := (w_div_L₀_sq_tendsto.const_mul (CR * (C : ℝ))).mul model_sums_rate_tendsto
  have h3 : Tendsto (fun X => (CK / L₀ X) * modelSumsRate X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (inv_L₀_tendsto.const_mul CK).mul model_sums_rate_tendsto
  have h4 := H_mul_tauGlobalBeta_div_L₀_tendsto.const_mul (2 * CK)
  unfold lowModelErrorF
  simpa only [mul_zero, add_zero] using ((h1.add h2).add h3).add h4

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
theorem eventually_Cw_le_L₀ (C : ℕ) :
    ∀ᶠ X : ℝ in atTop, (C : ℝ) * (w X : ℝ) ≤ L₀ X := by
  have hratio : Tendsto (fun X => ((C : ℝ) * (w X : ℝ)) / L₀ X)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using w_div_L₀_tendsto.const_mul (C : ℝ)
  filter_upwards [L₀_tendsto.eventually_gt_atTop 0,
    hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with X hL hw
  exact ((div_lt_one hL).mp hw).le

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
theorem low_plus_model_transfer_f_majorant {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (_hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧ ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖deepPlusContributionF f X u -
          poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
            (L₀ X) (LambertDigits.Collision.H X)‖ ≤ lowModelErrorF C CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  filter_upwards [two_shift_test_uniform LambertDigits.Sieve.model_lemma26_uniform,
    L₀_tendsto.eventually_ge_atTop 1, eventually_Cw_le_L₀ C,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    global_omega_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hL hw hsqrt hAusnahme hlam
  intro u hu
  have hLp : 0 < L₀ X := lt_of_lt_of_le zero_lt_one hL
  have hu2 : 2 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := by linarith
  have hsp : 0 < Real.sqrt X := by linarith
  let mu := LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)
  let M := CK / L₀ X
  let A := CR * ((C : ℝ) * (w X : ℝ)) / (L₀ X) ^ 2
  let ε := 16 / lambda X ^ 4 + 1 / u
  have hmu : 0 ≤ mu := LambertDigits.Arithmetic.Model.ModelImport.mean_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M := hKern (L₀ X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ (C : ℝ) * (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x :=
    hRest (L₀ X) hLp ((C : ℝ) * (w X : ℝ)) (by positivity) hw
  have hProfil : ∀ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ‖plusProfileSourcesMean X u (L₀ X) b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b)))‖ ≤ ε := by
    intro b hb
    have hh := hTest u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b))) 1
        (fun j => norm_profile_le_one hLp _)
    rw [mean_difference_mean_eq_sources_mean_plus X u b
      (fun x : ℝ => Complex.ofReal (gridProfile (L₀ X) x))] at hh
    simpa only [mul_one, plusProfileSourcesMean, mu, ε] using hh
  have hKernel : ∀ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
        poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ M * ε := by
    intro b hb
    have hh := hTest u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      (fun j => kernel (L₀ X) ((j : ℝ) + b)) M (fun j => hK _)
    rw [mean_difference_mean_eq_sources_mean_plus] at hh
    refine hh.trans_eq ?_
    dsimp only [ε]
    ring
  have hpoint := deep_plus_contribution_f_poisson_le hf hC hup hmu hL hA hK hshift hProfil hKernel
  simp only [poisson_kernel_plus_eq_minus] at hpoint
  have hRate : (LambertDigits.Collision.H X : ℝ) * ε ≤ modelSumsRate X := model_sums_rate_u_le hsp hu.1
  have hBad : globalOmegaException X u ≤ tauGlobalBeta X := hAusnahme u hu.1
  have hAL : A * (3 * L₀ X) = (3 * CR * (C : ℝ)) * ((w X : ℝ) / L₀ X) := by
    dsimp only [A]
    field_simp
  calc
    _ ≤ A * (3 * L₀ X + (LambertDigits.Collision.H X : ℝ) * ε) +
        2 * M * (LambertDigits.Collision.H X : ℝ) * globalOmegaException X u +
          (LambertDigits.Collision.H X : ℝ) * (M * ε) := hpoint
    _ = (3 * CR * (C : ℝ)) * ((w X : ℝ) / L₀ X) +
        A * ((LambertDigits.Collision.H X : ℝ) * ε) + M * ((LambertDigits.Collision.H X : ℝ) * ε) +
          (2 * CK) * ((LambertDigits.Collision.H X : ℝ) * globalOmegaException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * CR * (C : ℝ)) * ((w X : ℝ) / L₀ X) + A * modelSumsRate X +
        M * modelSumsRate X +
          (2 * CK) * ((LambertDigits.Collision.H X : ℝ) * tauGlobalBeta X / L₀ X) := by
      apply add_le_add
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM)
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg _)) hLp.le) (by positivity)
    _ = lowModelErrorF C CK CR X := by
      unfold lowModelErrorF
      dsimp only [A, M]
      ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
theorem low_plus_model_transfer_f_uniform {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖deepPlusContributionF f X u -
        poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
          (L₀ X) (LambertDigits.Collision.H X)‖ ≤ ε := by
  obtain ⟨CK, CR, _hCK, _hCR, hbound⟩ := low_plus_model_transfer_f_majorant hf C hC1 hC
  filter_upwards [hbound,
    (low_model_error_f_tendsto C CK CR).eventually (ge_mem_nhds hε)] with X hX hεX
  intro u hu
  exact (hX u hu).trans hεX

/-- A uniform low-frequency endpoint with the actual established sieve model.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused low-frequency transfer. -/
theorem low_frequency_f_uniform {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖deepPlusContributionF f X u - (1 / 2 : ℂ)‖ ≤ ε := by
  filter_upwards [low_plus_model_transfer_f_uniform hf C hC1 hC (ε / 2) (half_pos hε),
    poisson_kernel_sum_uniform (ε / 2) (half_pos hε)] with X hMod hPoi
  intro u hu0 hu1
  calc
    _ ≤ ‖deepPlusContributionF f X u -
        poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
          (L₀ X) (LambertDigits.Collision.H X)‖ +
        ‖poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
          (L₀ X) (LambertDigits.Collision.H X) - (1 / 2 : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hMod u ⟨hu0, hu1⟩) (hPoi u ⟨hu0, hu1⟩)
    _ = ε := by ring

#print axioms low_model_error_f_tendsto
#print axioms low_plus_model_transfer_f_majorant
#print axioms low_plus_model_transfer_f_uniform
#check @low_frequency_f_uniform
#print axioms low_frequency_f_uniform

end LambertDigits.Additive.Model
