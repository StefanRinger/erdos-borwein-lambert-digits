import LambertDigits.Collision.LowFrequencyPlusModel
import LambertDigits.Collision.LowFrequencyRates
import LambertDigits.Collision.PoissonSymmetry

/-!
# The actual uniform low frequency model transfer

The kernel and envelope constants are chosen from the established
theorems about the actual Fourier kernel. Afterwards, the sole input
is the explicitly named uniform model assumption and its realized
two-shift adapter. The outer error is independent of u.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem low_plus_model_transfer_majorant (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧ ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖deepPlusContribution X u -
          poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
            (L₀ X) (H X)‖ ≤ lowModelError CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  filter_upwards [two_shift_test_uniform hModell, L₀_tendsto.eventually_ge_atTop 1,
    eventually_w_le_L₀, Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    global_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hL hw hsqrt hAusnahme hlam
  intro u hu
  have hLp : 0 < L₀ X := lt_of_lt_of_le zero_lt_one hL
  have hu2 : 2 ≤ u := hsqrt.trans hu.1
  have hup : 0 < u := by linarith
  have hsp : 0 < Real.sqrt X := by linarith
  have hlamp : 0 < lambda X := by linarith
  let mu := LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)
  let M := CK / L₀ X
  let A := CR * (w X : ℝ) / (L₀ X) ^ 2
  let ε := 16 / lambda X ^ 4 + 1 / u
  have hmu : 0 ≤ mu := LambertDigits.Arithmetic.Model.ModelImport.mean_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M := hKern (L₀ X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x :=
    hRest (L₀ X) hLp (w X : ℝ) (Nat.cast_nonneg _) hw
  have hProfil : ∀ b ∈ Icc 1 (H X),
      ‖plusProfileSourcesMean X u (L₀ X) b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b)))‖ ≤ ε := by
    intro b hb
    have hh := hTest u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) + b))) 1
        (fun j => norm_profile_le_one hLp _)
    rw [mean_difference_mean_eq_sources_mean_plus X u b
      (fun x : ℝ => Complex.ofReal (gridProfile (L₀ X) x))] at hh
    simpa only [mul_one, plusProfileSourcesMean, mu, ε] using hh
  have hKernel : ∀ b ∈ Icc 1 (H X),
      ‖sourcesMean u (fun n => kernel (L₀ X) (meanPlusDefect X u n b)) -
        poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) + b))‖ ≤ M * ε := by
    intro b hb
    have hh := hTest u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      (fun j => kernel (L₀ X) ((j : ℝ) + b)) M (fun j => hK _)
    rw [mean_difference_mean_eq_sources_mean_plus] at hh
    refine hh.trans_eq ?_
    dsimp only [ε]
    ring
  have hpoint := deep_plus_contribution_poisson_le hup hmu hL hA hK hshift hProfil hKernel
  simp only [poisson_kernel_plus_eq_minus] at hpoint
  have hRate : (H X : ℝ) * ε ≤ modelSumsRate X := model_sums_rate_u_le hsp hu.1
  have hBad : globalException X u ≤ globalBeta X := hAusnahme u hu.1
  have hAL : A * (3 * L₀ X) = (3 * CR) * ((w X : ℝ) / L₀ X) := by
    dsimp only [A]
    field_simp
  calc
    _ ≤ A * (3 * L₀ X + (H X : ℝ) * ε) +
        2 * M * (H X : ℝ) * globalException X u + (H X : ℝ) * (M * ε) := hpoint
    _ = (3 * CR) * ((w X : ℝ) / L₀ X) + A * ((H X : ℝ) * ε) +
        M * ((H X : ℝ) * ε) + (2 * CK) * ((H X : ℝ) * globalException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * CR) * ((w X : ℝ) / L₀ X) + A * modelSumsRate X +
        M * modelSumsRate X + (2 * CK) * ((H X : ℝ) * globalBeta X / L₀ X) := by
      apply add_le_add
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM)
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg _)) hLp.le) (by positivity)
    _ = lowModelError CK CR X := by
      unfold lowModelError
      dsimp only [A, M]
      ring

/-- The actual low frequency kernel sum and its full sum against two
Poisson variables become uniformly close on every inner scale. -/
theorem low_plus_model_transfer_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖deepPlusContribution X u -
        poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
          (L₀ X) (H X)‖ ≤ ε := by
  obtain ⟨CK, CR, _hCK, _hCR, hbound⟩ := low_plus_model_transfer_majorant hModell
  filter_upwards [hbound, (low_model_error_tendsto CK CR).eventually (ge_mem_nhds hε)]
    with X hX hεX
  intro u hu
  exact (hX u hu).trans hεX

#print axioms low_plus_model_transfer_majorant
#print axioms low_plus_model_transfer_uniform

end LambertDigits.Collision
