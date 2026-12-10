import LambertDigits.Pisot.Transfer.MultiplicativeTruncationSource
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationMatrix

/-! # A vanishing common-cut rate on the original Section scales
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem multiplicativeGeometricError_tendsto_zero {η c r : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1)
    (hcr : η * c ≤ -Real.log r) :
    Tendsto (fun Y : ℕ => (multiplicativeD Y : ℝ) *
      (1 + Real.log (4 * (multiplicativeN Y : ℝ))) * r ^ multiplicativeH η c Y)
      atTop (𝓝 0) := by
  have hexp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (multiplicative_lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 6
  simp only [mul_zero] at hexp
  apply squeeze_zero' _ _ hexp
  · filter_upwards [multiplicative_n_tendsto.eventually_ge_atTop 1] with Y hN
    have hlog : 0 ≤ 1 + Real.log (4 * (multiplicativeN Y : ℝ)) := by
      have hh := Real.log_nonneg (show (1 : ℝ) ≤ 4 * multiplicativeN Y by linarith)
      linarith
    positivity
  · have hlogbounds : ∀ᶠ Y : ℕ in atTop,
        Real.log (Real.log (multiplicativeN Y : ℝ)) ≤ multiplicativeLambda Y + Real.log 2 := by
      filter_upwards [(tendsto_natCast_atTop_atTop :
        Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually
          LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_N_bounds] with Y hY
      simpa only [multiplicative_n_cast] using hY.2
    filter_upwards [hlogbounds, multiplicative_lambda_tendsto.eventually_gt_atTop 0,
      multiplicative_nu_tendsto.eventually_ge_atTop 16,
      multiplicative_n_tendsto.eventually_gt_atTop 1] with Y hlogN hlam hnu hN
    have hN0 : (0 : ℝ) < multiplicativeN Y := by linarith
    have hE1 : 1 ≤ Real.exp (multiplicativeLambda Y) := Real.one_le_exp_iff.mpr hlam.le
    have hD : (multiplicativeD Y : ℝ) ≤ Real.exp (multiplicativeLambda Y) := by
      have hquarter := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda hlam hnu
      have hlin := Real.add_one_le_exp (multiplicativeLambda Y)
      linarith
    have hlogN' : Real.log (multiplicativeN Y : ℝ) ≤ 2 * Real.exp (multiplicativeLambda Y) := by
      have hh := Real.exp_le_exp.mpr hlogN
      rw [Real.exp_log (Real.log_pos hN), Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
      nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at hh ⊢
      exact hh
    have hlog : 1 + Real.log (4 * (multiplicativeN Y : ℝ)) ≤
        6 * Real.exp (multiplicativeLambda Y) := by
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN0.ne']
      linarith
    have hlog0 : 0 ≤ 1 + Real.log (4 * (multiplicativeN Y : ℝ)) := by
      have hh := Real.log_nonneg (show (1 : ℝ) ≤ 4 * multiplicativeN Y by linarith)
      linarith
    have hceil : 4 * multiplicativeLambda Y / (η * c) ≤ (multiplicativeH η c Y : ℝ) := Nat.le_ceil _
    have hceil' := (div_le_iff₀ (mul_pos hη hc)).mp hceil
    have hpow : r ^ multiplicativeH η c Y ≤ Real.exp (-4 * multiplicativeLambda Y) := by
      calc
        _ = Real.exp ((multiplicativeH η c Y : ℝ) * Real.log r) := by
          rw [Real.exp_nat_mul, Real.exp_log hr0]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonneg_left hcr
            (Nat.cast_nonneg (multiplicativeH η c Y) : (0 : ℝ) ≤ multiplicativeH η c Y)
          nlinarith
    calc
      _ ≤ (Real.exp (multiplicativeLambda Y) * (6 * Real.exp (multiplicativeLambda Y))) *
          Real.exp (-4 * multiplicativeLambda Y) :=
        mul_le_mul (mul_le_mul hD hlog hlog0 (Real.exp_pos _).le) hpow
          (pow_nonneg hr0.le _) (by positivity)
      _ = 6 * Real.exp (-(2 * multiplicativeLambda Y)) := by
        rw [show Real.exp (multiplicativeLambda Y) * (6 * Real.exp (multiplicativeLambda Y)) *
            Real.exp (-4 * multiplicativeLambda Y) =
            6 * (Real.exp (multiplicativeLambda Y) * Real.exp (multiplicativeLambda Y) *
              Real.exp (-4 * multiplicativeLambda Y)) by ring]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

def multiplicativeTruncationErrorBound {q : ℕ} (v : Fin q → ℝ)
    (β η C B ρ c : ℝ) (Y : ℕ) : ℝ :=
  (q : ℝ) ^ η *
    (‖v‖ ^ η *
      (multiplicativeSourceMoment C Y * ((β ^ η)⁻¹) ^ (multiplicativeH η c Y + 1) /
          (1 - (β ^ η)⁻¹) +
        (4 * C * (β ^ η)⁻¹) * natTail
          (fun j : ℕ => ((j : ℝ) + 1) ^ (2 : ℕ) * (Real.sqrt ((β ^ η)⁻¹)) ^ j)
          (multiplicativeN Y)) +
      multiplicativeSourceMoment C Y * B ^ η *
        ((ρ ^ η) ^ (multiplicativeH η c Y + 1) / (1 - ρ ^ η)))

theorem multiplicativeTruncationErrorBound_tendsto_zero {q : ℕ} (v : Fin q → ℝ)
    {β η C B ρ c : ℝ} (hβ : 1 < β) (hη : 0 < η)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ) :
    Tendsto (multiplicativeTruncationErrorBound v β η C B ρ c) atTop (𝓝 0) := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hγ0 : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  have hr0 : 0 < (β ^ η)⁻¹ := inv_pos.mpr hγ0
  have hr1 : (β ^ η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hρp0 : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ0 _
  have hρp1 : ρ ^ η < 1 := Real.rpow_lt_one hρ0.le hρ1 hη
  have hcr : η * c ≤ -Real.log ((β ^ η)⁻¹) := by
    rw [Real.log_inv, neg_neg, Real.log_rpow hβ0]
    exact mul_le_mul_of_nonneg_left hcβ hη.le
  have hcs : η * c ≤ -Real.log (ρ ^ η) := by
    rw [Real.log_rpow hρ0]
    have hm := mul_le_mul_of_nonneg_left hcρ hη.le
    nlinarith
  have hforward := multiplicativeGeometricError_tendsto_zero hη hc hr0 hr1 hcr
  have hbackward := multiplicativeGeometricError_tendsto_zero hη hc hρp0 hρp1 hcs
  have hsqrt0 : 0 < Real.sqrt ((β ^ η)⁻¹) := Real.sqrt_pos.2 hr0
  have hsqrt : ‖Real.sqrt ((β ^ η)⁻¹)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hsqrt0.le]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  have hN : Tendsto multiplicativeN atTop atTop :=
    tendsto_natCast_atTop_iff.mp multiplicative_n_tendsto
  have htail := (natTail_tendsto_zero
    (summable_shifted_polynomial_geometric 2 hsqrt0 hsqrt)).comp hN
  have h := (((hforward.const_mul (8 * C * (β ^ η)⁻¹ / (1 - (β ^ η)⁻¹))).add
    (htail.const_mul (4 * C * (β ^ η)⁻¹))).const_mul (‖v‖ ^ η)).add
      (hbackward.const_mul (8 * C * B ^ η * ρ ^ η / (1 - ρ ^ η)))
  have hfinal := h.const_mul ((q : ℝ) ^ η)
  norm_num only [mul_zero, add_zero] at hfinal
  convert hfinal using 1
  funext Y
  dsimp [multiplicativeTruncationErrorBound, multiplicativeSourceMoment]
  simp only [pow_succ]
  ring

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicativeGeometricError_tendsto_zero
#print axioms LambertDigits.Pisot.Transfer.multiplicativeTruncationErrorBound_tendsto_zero
