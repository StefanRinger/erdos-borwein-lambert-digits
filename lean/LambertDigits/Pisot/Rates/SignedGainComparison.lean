import LambertDigits.Pisot.Rates.SignedCoverage
import LambertDigits.Pisot.Rates.EffectiveModelAtMass
import LambertDigits.Rates.Pisot.Arithmetic.ExpectedGain

/-! Finite comparison of the actual signed and forward couplings. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle actualCubeMeanGain)
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology BigOperators
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {a : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ)
/-- `thm:rate-pisot`: exact finite pivot comparison on the actual signed source.
-/
theorem signed_pivot_comparison_of_mass (hpadding : 0 ≤ padding) {β κ : ℝ}
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
      (multiplicativePivotData d padding bottom β κ).actualMeanPivotCount Y
        (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeCountMean d padding bottom β κ Y +
        ((Fintype.card (multiplicativeDilation d padding Y) * multiplicativeLPrime d padding Y : ℕ) : ℝ) *
          (8 / multiplicativeLambda d padding Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d padding bottom β κ
  have hparam := multiplicative_pivot_data_parameter d padding bottom β κ
  have hK := signed_model_of_mass d hpadding Y hmass
  have hTV := forward_model_of_mass d hpadding (multiplicativeTheta d padding bottom β κ) (fun _ _ _ _ _ => 0) Y hmass
  have hN := two_modulus_le_sample d 2 Y (signed_arithmetic_old_tests d padding Y hmass)
  have hQ : 0 < frameworkModulus (multiplicativeD d padding Y) := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact Q_pos d Y
  have hN' : 2 * frameworkModulus (multiplicativeD d padding Y) ≤ multiplicativeN d padding Y := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact hN
  have hs := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin (frameworkModulus (multiplicativeD d padding Y))))) =>
    multiplicative_pivot_comparison_per_class d padding bottom β κ Y s (hK s) hQ hN'
      (multiplicative_arithmetic_data_source_weight d padding _ _ Y s)
        (hTV ⟨s.val, by simpa only [modulus_eq_active] using s.isLt⟩))
  have hh := div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (frameworkModulus (multiplicativeD d padding Y)) : (0 : ℝ) ≤ _)
  have hQne : (frameworkModulus (multiplicativeD d padding Y) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hQne] at hh
  simpa only [ModelData.actualMeanPivotCount, multiplicativeCountMean,
    uniformMean, Fintype.card_fin, multiplicativeAssemblyPivot, Nat.cast_sum,
    C, multiplicativePivotData, multiplicativeArithmeticData] using hh

/-- `thm:rate-pisot`: exact finite gain comparison on the actual signed source.
-/
theorem signed_gain_comparison_of_mass (hpadding : 0 ≤ padding) {β κ : ℝ}
    (hbottom : 0 < bottom) (hβ : 1 < β) (hκ : 0 < κ)
    (Y : ℕ) (hmass : signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ ≤ lambda d Y) :
      actualCubeMeanGain d (multiplicativePivotData d padding bottom β κ) Y
        (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeGainMean d padding bottom β κ Y +
        ((Fintype.card (multiplicativeDilation d padding Y) : ℝ) * multiplicativeLPrime d padding Y *
          (8 / multiplicativeLambda d padding Y ^ (4 : ℕ))) *
            Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 := by
  have hcount := signed_pivot_comparison_of_mass (β:=β) (κ:=κ) d padding bottom hpadding Y
    ((le_max_left _ _).trans hmass)
  have hθ := signed_theta_range_of_mass d hbottom hβ hκ Y hmass
  have hg : 0 ≤ Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2])))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hcount hg
  rw [multiplicative_gain_mean_eq_count]
  have htheta : (multiplicativePivotData d padding bottom β κ).theta Y =
      multiplicativeTheta d padding bottom β κ Y := rfl
  simpa only [actualCubeMeanGain, htheta, add_mul, mul_div_assoc, Nat.cast_mul] using hh

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signed_pivot_comparison_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_gain_comparison_of_mass
