import LambertDigits.Normality.Divergence.Pisot.CouplingGain
import LambertDigits.Normality.Divergence.Pisot.SourceBridge
import LambertDigits.Normality.Divergence.Pisot.ForwardCoefficients
import LambertDigits.Normality.Divergence.Pisot.ModelBounds

/-! # The actual mean gain of the multiplicative torus frame

coverage is used with the proved real β normalization. The change
from the forward coupling to the joint signed source is the proved
bounded coupling comparison with a vanishing error ratio.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open scoped Classical Topology BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem eventually_multiplicative_pivot_comparison {β κ : ℝ}
    :
    ∀ᶠ Y in atTop,
      (multiplicativePivotData d β κ).actualMeanPivotCount Y
        (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
        (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
        (ActiveParameters.reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeCountMean d β κ Y +
        ((Fintype.card (multiplicativeDilation d Y) * multiplicativeLPrime d Y : ℕ) : ℝ) *
          (8 / multiplicativeLambda d Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d β κ
  have hparam := multiplicative_pivot_data_parameter d β κ
  filter_upwards [eventually_multiplicative_model d,
    C.actual_model_bound_of_paperParameters hparam
      (by decide : 2 ≤ 2), ActiveParameters.AP_size_eventually d]
      with Y hK hTV hN
  have hQ : 0 < frameworkModulus (multiplicativeD d Y) := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact ActiveParameters.Q_pos d Y
  have hN' : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact hN
  have hs := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin (frameworkModulus (multiplicativeD d Y))))) =>
    multiplicative_pivot_comparison_per_class d β κ Y s (hK s) hQ hN'
      (multiplicative_arithmetic_data_source_weight d _ _ Y s) (hTV s))
  have hh := div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (frameworkModulus (multiplicativeD d Y)) : (0 : ℝ) ≤ _)
  have hQne : (frameworkModulus (multiplicativeD d Y) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hQne] at hh
  simpa only [ModelData.actualMeanPivotCount, multiplicativeCountMean,
    uniformMean, Fintype.card_fin, multiplicativeAssemblyPivot, Nat.cast_sum,
    C, multiplicativePivotData, multiplicativeArithmeticData] using hh

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem eventually_multiplicative_gain_comparison {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop,
      actualCubeMeanGain d (multiplicativePivotData d β κ) Y
        (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
        (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
        (ActiveParameters.reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeGainMean d β κ Y +
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeLPrime d Y *
          (8 / multiplicativeLambda d Y ^ (4 : ℕ))) *
            Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  filter_upwards [eventually_multiplicative_pivot_comparison (β := β) (κ := κ) d,
    eventually_multiplicative_theta d hβ hκ] with Y hcount hθ
  have hg : 0 ≤ Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2])))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hcount hg
  rw [multiplicative_gain_mean_eq_count]
  have htheta : (multiplicativePivotData d β κ).theta Y =
      multiplicativeTheta d β κ Y := rfl
  simpa only [actualCubeMeanGain, htheta, add_mul, mul_div_assoc, Nat.cast_mul] using hh

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem exists_multiplicative_gain_mean_rate {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∃ rho : ℕ → ℝ, Tendsto rho atTop (𝓝 1) ∧
      ∀ᶠ Y in atTop, rho Y *
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y) *
          Real.logb 2 β ≤ multiplicativeGainMean d β κ Y := by
  let C := multiplicativePivotData d β κ
  let angle := multiplicativeAngle a β
  have hangle : 0 < angle := multiplicative_angle_pos d hβ
  have hparam := multiplicative_pivot_data_parameter d β κ
  have hcoeff : C.CoefficientIdentity := multiplicative_arithmetic_data_coefficients d _ _
  obtain ⟨A, hA, hlim, hforward⟩ := actualCubeMeanGain_lower_of_paperParameters d C
    hparam hβ hangle
    (multiplicative_angle_log d β) hκ hcoeff (fun _ => rfl)
  let rho : ℕ → ℝ := fun Y => realCoverageScoreLower d β angle κ A Y -
    cubeCouplingGainPenalty d β angle κ Y
  refine ⟨rho, ?_, ?_⟩
  · simpa only [sub_zero] using hlim.sub (cubeCouplingGainPenalty_tendsto d hangle)
  · filter_upwards [hforward, eventually_multiplicative_gain_comparison d hβ hκ,
      eventually_multiplicative_theta d hβ hκ,
      eventually_J_le_four_ell d,
      (ActiveParameters.ell_tendsto d).eventually_gt_atTop 0]
        with Y hforward hcompare hθ hJ hL
    let M : ℝ := Fintype.card (multiplicativeDilation d Y)
    let L : ℝ := multiplicativeEll d Y
    let cap : ℝ := M * L * Real.logb 2 β
    have hM : 0 < M := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_coe, Nat.card_Ioc]
      have hD : 1 ≤ multiplicativeD d Y := ActiveParameters.D_pos d Y
      change 0 < multiplicativeD d Y - multiplicativeD d Y / 2
      omega
    have hL' : 0 < L := Nat.cast_pos.mpr hL
    have hlogb : 0 < Real.logb 2 β := by
      rw [Real.logb]
      exact div_pos (Real.log_pos hβ) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hcap : 0 < cap := mul_pos (mul_pos hM hL') hlogb
    have hJ' : (multiplicativeLPrime d Y : ℝ) ≤ 4 * L := by
      exact hJ
    have hcost := normalized_two_couplings_cost_le hβ ⟨hθ.1, hθ.2.le⟩ hM hL' hJ'
      (lambdaValue := multiplicativeLambda d Y)
    have hcompare' := div_le_div_of_nonneg_right hcompare hcap.le
    rw [add_div] at hcompare'
    have htotal : realCoverageScoreLower d β angle κ A Y ≤
        multiplicativeGainMean d β κ Y / cap +
          cubeCouplingGainPenalty d β angle κ Y :=
      hforward.trans (hcompare'.trans (add_le_add le_rfl hcost))
    have hr : rho Y ≤ multiplicativeGainMean d β κ Y / cap := by
      dsimp only [rho]
      linarith
    have hm := (le_div_iff₀ hcap).mp hr
    simpa only [cap, M, L, mul_assoc] using hm

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
def multiplicativeGainError (β κ : ℝ) (Y : ℕ) : ℝ :=
  max 0 (1 - multiplicativeGainMean d β κ Y /
    ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β))

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_entropy_magnitude_pos {β : ℝ} (hβ : 1 < β) {Y : ℕ}
    (hL : 0 < multiplicativeEll d Y) :
    0 < (Fintype.card (multiplicativeDilation d Y) : ℝ) *
      multiplicativeEll d Y * Real.logb 2 β := by
  have hM : 0 < Fintype.card (multiplicativeDilation d Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc]
    have hD : 1 ≤ multiplicativeD d Y := ActiveParameters.D_pos d Y
    change 0 < multiplicativeD d Y - multiplicativeD d Y / 2
    omega
  have hlog : 0 < Real.logb 2 β := by
    rw [Real.logb]
    exact div_pos (Real.log_pos hβ) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hL)) hlog

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_gain_error_nonneg (β κ : ℝ) (Y : ℕ) :
    0 ≤ multiplicativeGainError d β κ Y := le_max_left _ _

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem multiplicative_gain_error_tendsto {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    Tendsto (multiplicativeGainError d β κ) atTop (𝓝 0) := by
  obtain ⟨rho, hlim, hgain⟩ := exists_multiplicative_gain_mean_rate d hβ hκ
  have hu : Tendsto (fun Y => max (0 : ℝ) (1 - rho Y)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hlim.const_sub 1)
  apply squeeze_zero' (Eventually.of_forall (multiplicative_gain_error_nonneg d β κ)) _ hu
  filter_upwards [hgain, (ActiveParameters.ell_tendsto d).eventually_gt_atTop 0]
    with Y hY hL
  have hcap := multiplicative_entropy_magnitude_pos d hβ hL
  have hr : rho Y ≤ multiplicativeGainMean d β κ Y /
      ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) := by
    apply (le_div_iff₀ hcap).mpr
    simpa only [mul_assoc] using hY
  exact max_le_max le_rfl (sub_le_sub_left hr 1)

/-- Paper: thm:J (Theorem 7.1), Appendix: the actual signed-source gain and exact coupling transport.
-/
theorem eventually_multiplicative_gain_mean_framework {β κ : ℝ}
    (hβ : 1 < β) :
    ∀ᶠ Y in atTop, (1 - multiplicativeGainError d β κ Y) *
      ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y) *
        Real.logb 2 β ≤ multiplicativeGainMean d β κ Y := by
  filter_upwards [(ActiveParameters.ell_tendsto d).eventually_gt_atTop 0] with Y hL
  have hcap := multiplicative_entropy_magnitude_pos d hβ hL
  have hh : 1 - multiplicativeGainMean d β κ Y /
      ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) ≤
        multiplicativeGainError d β κ Y := le_max_right _ _
  have hr : 1 - multiplicativeGainError d β κ Y ≤
      multiplicativeGainMean d β κ Y /
        ((Fintype.card (multiplicativeDilation d Y) : ℝ) * multiplicativeEll d Y * Real.logb 2 β) := by
    linarith
  have h := (le_div_iff₀ hcap).mp hr
  simpa only [mul_assoc] using h

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_pivot_comparison
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_pivot_comparison

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_comparison
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_comparison

#check LambertDigits.Normality.Divergence.Pisot.exists_multiplicative_gain_mean_rate
#print axioms LambertDigits.Normality.Divergence.Pisot.exists_multiplicative_gain_mean_rate

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_entropy_magnitude_pos
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_entropy_magnitude_pos

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_error_nonneg
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_error_nonneg

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_error_tendsto
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_error_tendsto

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_mean_framework
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_mean_framework
