import LambertDigits.Collision.MarksSourcesMean
import LambertDigits.Collision.LowFrequencyRates

/-!
# The complete marked low frequency model transfer

The actual marked source average
is decomposed exactly on the global good event. Before coupling, the
source dependent remainder difference is controlled by an unmarked
envelope. Only the remaining periodically marked kernel uses the
model on residue classes. The outer error bound is independent of
u, R and γ.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def lowTauModelError (CK CR X : ℝ) : ℝ :=
  (3 * CR) * ((w X : ℝ) / L₀ X) +
    (CR * ((w X : ℝ) / (L₀ X) ^ 2)) * modelSumsRate X +
    (CK / L₀ X) * modelSumsRate X +
    (2 * CK) * ((H X : ℝ) * tauGlobalBeta X / L₀ X)

theorem low_tau_model_error_tendsto (CK CR : ℝ) :
    Tendsto (lowTauModelError CK CR) atTop (𝓝 0) := by
  have h1 := w_div_L₀_tendsto.const_mul (3 * CR)
  have h2 := (w_div_L₀_sq_tendsto.const_mul CR).mul model_sums_rate_tendsto
  have h3 : Tendsto (fun X => (CK / L₀ X) * modelSumsRate X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (inv_L₀_tendsto.const_mul CK).mul model_sums_rate_tendsto
  have h4 := H_mul_tauGlobalBeta_div_L₀_tendsto.const_mul (2 * CK)
  unfold lowTauModelError
  simpa only [mul_zero, add_zero] using ((h1.add h2).add h3).add h4

/-- A common actual majorant, before the fixed periodic mark cutoff
used to evaluate the limit. -/
theorem low_tau_model_transfer_majorant (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧ ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X, ∀ R : ℕ, ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
        ‖deepTauContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ ≤
          lowTauModelError CK CR X := by
  obtain ⟨CK, hCK, hKern⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hRest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  filter_upwards [two_shift_test_uniform hModell, marks_model_test_uniform hModell,
    L₀_tendsto.eventually_ge_atTop 1, eventually_w_le_L₀,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2,
    tau_global_exception_uniform, lambda_tendsto.eventually_ge_atTop 1]
    with X hTest hMark hL hw hsqrt hAusnahme hlam
  intro u hu R γ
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
      ‖profileSourcesMean X u (L₀ X) b - poissonDifferenceMean mu
        (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - b)))‖ ≤ ε := by
    intro b hb
    have hh := hTest u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      (fun j => Complex.ofReal (gridProfile (L₀ X) ((j : ℝ) - b))) 1
        (fun j => norm_profile_le_one hLp _)
    rw [mean_difference_mean_eq_sources_mean X u b
      (fun x : ℝ => Complex.ofReal (gridProfile (L₀ X) x))] at hh
    simpa only [mul_one, profileSourcesMean, mu, ε] using hh
  have hKernel : ∀ b ∈ Icc 1 (H X),
      ‖sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
          kernel (L₀ X) (meanDefect X u n b)) -
        (periodicPairMarkAverage (P X) R γ b u : ℂ) *
          poissonDifferenceMean mu (fun j => kernel (L₀ X) ((j : ℝ) - b))‖ ≤ M * ε := by
    intro b hb
    have hh := hMark u hu b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      R γ (kernel (L₀ X)) M hK
    refine hh.trans ?_
    dsimp only [ε]
    calc
      16 * M / lambda X ^ 4 = M * (16 / lambda X ^ 4) := by ring
      _ ≤ M * (16 / lambda X ^ 4 + 1 / u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM
  have hFirst := deep_tau_contribution_mean_le R γ hup hA hK hshift
  have hSecond := marked_middle_kernel_contribution_model_le R γ hKernel
  have hProf := mean_profile_sum_le hmu hL hProfil
  have hpoint : ‖deepTauContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ ≤
      A * (3 * L₀ X + (H X : ℝ) * ε) +
        2 * M * (H X : ℝ) * tauGlobalException X u + (H X : ℝ) * (M * ε) := by
    calc
      _ ≤ ‖deepTauContribution R γ X u - markedMiddleKernelContribution R γ X u‖ +
          ‖markedMiddleKernelContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (A * meanProfileSum X u (L₀ X) +
          2 * M * (H X : ℝ) * tauGlobalException X u) + (H X : ℝ) * (M * ε) :=
        add_le_add hFirst hSecond
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hProf hA) le_rfl) le_rfl
  have hRate : (H X : ℝ) * ε ≤ modelSumsRate X := model_sums_rate_u_le hsp hu.1
  have hBad : tauGlobalException X u ≤ tauGlobalBeta X := hAusnahme u hu.1
  have hAL : A * (3 * L₀ X) = (3 * CR) * ((w X : ℝ) / L₀ X) := by
    dsimp only [A]
    field_simp
  calc
    _ ≤ A * (3 * L₀ X + (H X : ℝ) * ε) +
        2 * M * (H X : ℝ) * tauGlobalException X u + (H X : ℝ) * (M * ε) := hpoint
    _ = (3 * CR) * ((w X : ℝ) / L₀ X) + A * ((H X : ℝ) * ε) +
        M * ((H X : ℝ) * ε) + (2 * CK) * ((H X : ℝ) * tauGlobalException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * CR) * ((w X : ℝ) / L₀ X) + A * modelSumsRate X +
        M * modelSumsRate X + (2 * CK) * ((H X : ℝ) * tauGlobalBeta X / L₀ X) := by
      apply add_le_add
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate hA))
          (mul_le_mul_of_nonneg_left hRate hM)
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg _)) hLp.le) (by positivity)
    _ = lowTauModelError CK CR X := by
      unfold lowTauModelError
      dsimp only [A, M]
      ring

theorem low_tau_model_transfer_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ R : ℕ, ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
        ‖deepTauContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ ≤ ε := by
  obtain ⟨CK, CR, _hCK, _hCR, hbound⟩ := low_tau_model_transfer_majorant hModell
  filter_upwards [hbound, (low_tau_model_error_tendsto CK CR).eventually (ge_mem_nhds hε)]
    with X hX hεX
  intro u hu R γ
  exact (hX u hu R γ).trans hεX

#print axioms low_tau_model_transfer_majorant
#print axioms low_tau_model_transfer_uniform

end LambertDigits.Collision
