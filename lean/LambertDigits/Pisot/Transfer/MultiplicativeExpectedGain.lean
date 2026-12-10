import LambertDigits.Pisot.Transfer.MultiplicativeCouplingGain
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSourceBridge
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticCoefficients

/-! # The actual mean gain of the multiplicative torus frame

coverage is used with the proved real β normalization. The change
from the forward coupling to the joint signed source is the proved
bounded coupling comparison with a vanishing error ratio.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open scoped Classical Topology BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarData a)

theorem eventually_multiplicative_pivot_comparison {eta c β κ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y in atTop,
      (multiplicativePivotData d eta c β κ).actualMeanPivotCount Y
        (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
        (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
        (ExponentialParameters.reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeCountMean d eta c β κ Y +
        ((Fintype.card (multiplicativeDilation Y) * multiplicativeLPrime eta c Y : ℕ) : ℝ) *
          (8 / multiplicativeLambda Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d eta c β κ
  have hparam := multiplicative_pivot_data_parameter d eta c β κ
  filter_upwards [eventually_multiplicative_model d heta hc,
    C.actual_model_bound_of_paperParameters hparam (multiplicative_reference_exponent_pos heta hc)
      (by decide : 2 ≤ 2), ExponentialParameters.AP_size_eventually]
      with Y hK hTV hN
  have hQ : 0 < frameworkModulus (multiplicativeD Y) := by
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact ExponentialParameters.Q_pos Y
  have hN' : 2 * frameworkModulus (multiplicativeD Y) ≤ multiplicativeN Y := by
    rw [(multiplicative_scales_eq_reference Y).2.2.2, (multiplicative_scales_eq_reference Y).2.1]
    exact hN
  have hs := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin (frameworkModulus (multiplicativeD Y))))) =>
    multiplicative_pivot_comparison_per_class d eta c β κ Y s (hK s) hQ hN'
      (multiplicative_arithmetic_data_source_weight d eta c _ _ Y s) (hTV s))
  have hh := div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (frameworkModulus (multiplicativeD Y)) : (0 : ℝ) ≤ _)
  have hQne : (frameworkModulus (multiplicativeD Y) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hQne] at hh
  simpa only [ExponentialData.actualMeanPivotCount, multiplicativeCountMean,
    uniformMean, Fintype.card_fin, multiplicativeAssemblyPivot, Nat.cast_sum,
    C, multiplicativePivotData, multiplicativeArithmeticData] using hh

theorem eventually_multiplicative_gain_comparison {eta c β κ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop,
      actualCubeMeanGain d (multiplicativePivotData d eta c β κ) Y
        (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
        (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
        (ExponentialParameters.reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeGainMean d eta c β κ Y +
        ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeLPrime eta c Y *
          (8 / multiplicativeLambda Y ^ (4 : ℕ))) *
            Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 := by
  filter_upwards [eventually_multiplicative_pivot_comparison (β := β) (κ := κ) d heta hc,
    eventually_multiplicative_theta d hβ hκ] with Y hcount hθ
  have hg : 0 ≤ Real.log (1 / multiplicativeTheta d β κ Y) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2])))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hcount hg
  rw [multiplicative_gain_mean_eq_count]
  have htheta : (multiplicativePivotData d eta c β κ).theta Y =
      multiplicativeTheta d β κ Y := rfl
  simpa only [actualCubeMeanGain, htheta, add_mul, mul_div_assoc, Nat.cast_mul] using hh

/-- Complete actual source gain. The function rho is explicitly the 
coverage lower rate minus the proved coupling-change penalty.
-/
theorem exists_multiplicative_gain_mean_rate {eta c β κ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) (hβ : 1 < β) (hκ : 0 < κ) :
    ∃ rho : ℕ → ℝ, Tendsto rho atTop (𝓝 1) ∧
      ∀ᶠ Y in atTop, rho Y *
        ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y) *
          Real.logb 2 β ≤ multiplicativeGainMean d eta c β κ Y := by
  let C := multiplicativePivotData d eta c β κ
  let angle := multiplicativeAngle a β
  have hangle : 0 < angle := multiplicative_angle_pos d hβ
  have hparam := multiplicative_pivot_data_parameter d eta c β κ
  have hcoeff : C.coefficientsIdentity := multiplicative_arithmetic_data_coefficients d eta c _ _
  obtain ⟨A, hA, hlim, hforward⟩ := actualCubeMeanGain_lower_of_paperParameters d C
    hparam (multiplicative_reference_exponent_pos heta hc) hβ hangle
    (multiplicative_angle_log d β) hκ hcoeff (fun _ => rfl)
  let rho : ℕ → ℝ := fun Y => realCoverageScoreLower d β angle κ A Y -
    cubeCouplingGainPenalty d β angle κ Y
  refine ⟨rho, ?_, ?_⟩
  · simpa only [sub_zero] using hlim.sub (cubeCouplingGainPenalty_tendsto d hangle)
  · filter_upwards [hforward, eventually_multiplicative_gain_comparison d heta hc hβ hκ,
      eventually_multiplicative_theta d hβ hκ,
      eventually_J_le_four_ell (multiplicative_reference_exponent_pos heta hc),
      ExponentialParameters.ell_tendsto.eventually_gt_atTop 0]
        with Y hforward hcompare hθ hJ hL
    let M : ℝ := Fintype.card (multiplicativeDilation Y)
    let L : ℝ := multiplicativeEll Y
    let cap : ℝ := M * L * Real.logb 2 β
    have hM : 0 < M := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_coe, Nat.card_Ioc]
      have hD : 0 < multiplicativeD Y := LambertDigits.Arithmetic.Model.PaperParameter.D_pos _
      change 0 < multiplicativeD Y - multiplicativeD Y / 2
      omega
    have hL' : 0 < L := Nat.cast_pos.mpr hL
    have hlogb : 0 < Real.logb 2 β := by
      rw [Real.logb]
      exact div_pos (Real.log_pos hβ) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hcap : 0 < cap := mul_pos (mul_pos hM hL') hlogb
    have hJ' : (multiplicativeLPrime eta c Y : ℝ) ≤ 4 * L := by
      rw [multiplicative_l_prime_eq_reference]
      exact hJ
    have hcost := normalized_two_couplings_cost_le hβ ⟨hθ.1, hθ.2.le⟩ hM hL' hJ'
      (lambdaValue := multiplicativeLambda Y)
    have hcompare' := div_le_div_of_nonneg_right hcompare hcap.le
    rw [add_div] at hcompare'
    have htotal : realCoverageScoreLower d β angle κ A Y ≤
        multiplicativeGainMean d eta c β κ Y / cap +
          cubeCouplingGainPenalty d β angle κ Y :=
      hforward.trans (hcompare'.trans (add_le_add le_rfl hcost))
    have hr : rho Y ≤ multiplicativeGainMean d eta c β κ Y / cap := by
      dsimp only [rho]
      linarith
    have hm := (le_div_iff₀ hcap).mp hr
    simpa only [cap, M, L, mul_assoc] using hm

def multiplicativeGainError (eta c β κ : ℝ) (Y : ℕ) : ℝ :=
  max 0 (1 - multiplicativeGainMean d eta c β κ Y /
    ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y * Real.logb 2 β))

theorem multiplicative_entropy_magnitude_pos {β : ℝ} (hβ : 1 < β) {Y : ℕ}
    (hL : 0 < multiplicativeEll Y) :
    0 < (Fintype.card (multiplicativeDilation Y) : ℝ) *
      multiplicativeEll Y * Real.logb 2 β := by
  have hM : 0 < Fintype.card (multiplicativeDilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc]
    have hD : 0 < multiplicativeD Y := LambertDigits.Arithmetic.Model.PaperParameter.D_pos _
    change 0 < multiplicativeD Y - multiplicativeD Y / 2
    omega
  have hlog : 0 < Real.logb 2 β := by
    rw [Real.logb]
    exact div_pos (Real.log_pos hβ) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hL)) hlog

theorem multiplicative_gain_error_nonneg (eta c β κ : ℝ) (Y : ℕ) :
    0 ≤ multiplicativeGainError d eta c β κ Y := le_max_left _ _

theorem multiplicative_gain_error_tendsto {eta c β κ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) (hβ : 1 < β) (hκ : 0 < κ) :
    Tendsto (multiplicativeGainError d eta c β κ) atTop (𝓝 0) := by
  obtain ⟨rho, hlim, hgain⟩ := exists_multiplicative_gain_mean_rate d heta hc hβ hκ
  have hu : Tendsto (fun Y => max (0 : ℝ) (1 - rho Y)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hlim.const_sub 1)
  apply squeeze_zero' (Eventually.of_forall (multiplicative_gain_error_nonneg d eta c β κ)) _ hu
  filter_upwards [hgain, ExponentialParameters.ell_tendsto.eventually_gt_atTop 0]
    with Y hY hL
  have hcap := multiplicative_entropy_magnitude_pos hβ hL
  have hr : rho Y ≤ multiplicativeGainMean d eta c β κ Y /
      ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y * Real.logb 2 β) := by
    apply (le_div_iff₀ hcap).mpr
    simpa only [mul_assoc] using hY
  exact max_le_max le_rfl (sub_le_sub_left hr 1)

/-- The final gain field of the entropy frame, at the actual W and actual reference source. -/
theorem eventually_multiplicative_gain_mean_framework {eta c β κ : ℝ}
    (hβ : 1 < β) :
    ∀ᶠ Y in atTop, (1 - multiplicativeGainError d eta c β κ Y) *
      ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y) *
        Real.logb 2 β ≤ multiplicativeGainMean d eta c β κ Y := by
  filter_upwards [ExponentialParameters.ell_tendsto.eventually_gt_atTop 0] with Y hL
  have hcap := multiplicative_entropy_magnitude_pos hβ hL
  have hh : 1 - multiplicativeGainMean d eta c β κ Y /
      ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y * Real.logb 2 β) ≤
        multiplicativeGainError d eta c β κ Y := le_max_right _ _
  have hr : 1 - multiplicativeGainError d eta c β κ Y ≤
      multiplicativeGainMean d eta c β κ Y /
        ((Fintype.card (multiplicativeDilation Y) : ℝ) * multiplicativeEll Y * Real.logb 2 β) := by
    linarith
  have h := (le_div_iff₀ hcap).mp hr
  simpa only [mul_assoc] using h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_pivot_comparison
#print axioms LambertDigits.Pisot.Transfer.exists_multiplicative_gain_mean_rate

#print axioms LambertDigits.Pisot.Transfer.multiplicative_gain_error_tendsto
#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_gain_mean_framework
