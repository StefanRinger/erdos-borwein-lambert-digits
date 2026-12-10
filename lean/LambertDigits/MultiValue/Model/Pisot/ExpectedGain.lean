import LambertDigits.MultiValue.Model.Pisot.CouplingGain
import LambertDigits.MultiValue.Model.Pisot.SourceBridge
import LambertDigits.MultiValue.Model.Pisot.ForwardCoefficients
import LambertDigits.MultiValue.Model.Pisot.ModelBounds
import LambertDigits.MultiValue.Model.Pisot.AdaptiveCoverage

/-! # Exact mean gain transport to the actual signed full source

arbitrary explicit selection families retain the
same original arithmetic marginal, with a proved 8/lambda^4 change cost.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open LambertDigits.Normality.Divergence.Pisot (framework_modulus_eq_dilation_crt_modulus)
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Pisot
set_option backward.isDefEq.respectTransparency false
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- the actual signed-source gain and exact coupling transport.
-/
theorem eventually_multiplicative_pivot_comparison (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) :
    ∀ᶠ Y in atTop,
      (multiplicativePivotData d theta).actualMeanPivotCount Y
        (P Y) ≤
      multiplicativeCountMean d theta P Y +
        ((Fintype.card (multiplicativeDilation d Y) * multiplicativeLPrime d Y : ℕ) : ℝ) *
          (8 / multiplicativeLambda d Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d theta
  have hparam := multiplicative_pivot_data_parameter d theta
  filter_upwards [eventually_multiplicative_model d,
    C.actual_model_bound_of_paperParameters hparam
      (by decide : 2 ≤ 2), LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel]
      with Y hK hTV hN
  have hQ : 0 < frameworkModulus (multiplicativeD d Y) := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_pos d.majorantModel Y
  have hN' : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact hN
  have hs := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin (frameworkModulus (multiplicativeD d Y))))) =>
    multiplicative_pivot_comparison_per_class d theta P Y s (hK s) hQ hN'
      (multiplicative_arithmetic_data_source_weight d _ _ Y s) (hTV s))
  have hh := div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (frameworkModulus (multiplicativeD d Y)) : (0 : ℝ) ≤ _)
  have hQne : (frameworkModulus (multiplicativeD d Y) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hQne] at hh
  simpa only [ModelData.actualMeanPivotCount, multiplicativeCountMean,
    uniformMean, Fintype.card_fin, multiplicativeAssemblyPivot, Nat.cast_sum,
    C, multiplicativePivotData, multiplicativeArithmeticData] using hh

/-- the actual signed-source gain and exact coupling transport.
-/
theorem eventually_multiplicative_gain_comparison (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1) :
    ∀ᶠ Y in atTop,
      LambertDigits.MultiValue.Model.Exponential.actualCubeMeanGain (multiplicativePivotData d theta) Y
        (P Y) ≤
      multiplicativeGainMean d theta P Y +
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeLPrime d Y *
          (8 / multiplicativeLambda d Y ^ (4 : ℕ))) *
            Real.log (1 / theta Y) / Real.log 2 := by
  filter_upwards [eventually_multiplicative_pivot_comparison d theta P,
    htheta] with Y hcount hθ
  have hg : 0 ≤ Real.log (1 / theta Y) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2])))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hcount hg
  rw [multiplicative_gain_mean_eq_count]
  have htheta : (multiplicativePivotData d theta).theta Y =
      theta Y := rfl
  simpa only [LambertDigits.MultiValue.Model.Exponential.actualCubeMeanGain, htheta, add_mul, mul_div_assoc, Nat.cast_mul] using hh

/-- the actual positive binary gain deficit.
-/
def multiplicativeGainError (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank)
    (β : ℝ) (Y : ℕ) : ℝ :=
  max 0 (1 - multiplicativeGainMean d theta P Y /
    ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β))

/-- the actual entropy magnitude is positive.
-/
theorem multiplicative_entropy_magnitude_pos {β : ℝ} (hβ : 1 < β) {Y : ℕ}
    (hL : 0 < multiplicativeEll d Y) :
    0 < (Fintype.card (multiplicativeDilation d Y) : ℝ) *
      multiplicativeEll d Y * Real.logb 2 β := by
  have hM : 0 < Fintype.card (multiplicativeDilation d Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc]
    have hD : 0 < multiplicativeD d Y := d.dilationNat_pos Y
    change 0 < multiplicativeD d Y - multiplicativeD d Y / 2
    omega
  have hlog : 0 < Real.logb 2 β := by
    rw [Real.logb]
    exact div_pos (Real.log_pos hβ) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hL)) hlog

/-- the actual entropy deficit is nonnegative.
-/
theorem multiplicative_gain_error_nonneg (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank)
    (β : ℝ) (Y : ℕ) : 0 ≤ multiplicativeGainError d theta P β Y := le_max_left _ _

/-- the exact gain-field inequality for the actual source.
-/
theorem eventually_multiplicative_gain_mean_framework (theta : ℕ → ℝ)
    (P : ℕ → SelectionParameters rank) {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ Y in atTop, (1 - multiplicativeGainError d theta P β Y) *
      ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y) *
        Real.logb 2 β ≤ multiplicativeGainMean d theta P Y := by
  filter_upwards [d.wordLengthNat_tendsto.eventually_gt_atTop 0] with Y hL
  have hcap := multiplicative_entropy_magnitude_pos d hβ hL
  have hh : 1 - multiplicativeGainMean d theta P Y /
      ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) ≤
        multiplicativeGainError d theta P β Y := le_max_right _ _
  have hr : 1 - multiplicativeGainError d theta P β Y ≤
      multiplicativeGainMean d theta P Y /
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) := by linarith
  have h := (le_div_iff₀ hcap).mp hr
  simpa only [mul_assoc] using h

#print axioms eventually_multiplicative_pivot_comparison
#print axioms eventually_multiplicative_gain_comparison
#print axioms eventually_multiplicative_gain_mean_framework
end LambertDigits.MultiValue.Model.Pisot
