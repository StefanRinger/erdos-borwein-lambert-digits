import LambertDigits.Rates.Pisot.Arithmetic.ForwardModelBounds
import LambertDigits.Rates.Pisot.Arithmetic.ForwardGain
import LambertDigits.Rates.Pisot.Arithmetic.GainPenalty
import LambertDigits.Rates.Pisot.Arithmetic.CouplingGain
import LambertDigits.Rates.Pisot.Arithmetic.SourceBridge
import LambertDigits.Rates.Pisot.Arithmetic.ForwardCoefficients
import LambertDigits.Rates.Pisot.Arithmetic.ModelBounds

/-! # The actual mean gain of the multiplicative torus frame

coverage is used with the proved real β normalization. The change
from the forward coupling to the joint signed source is the proved
bounded coupling comparison with a vanishing error ratio.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant LambertDigits.Averages
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle actualCubeMeanGain)
open LambertDigits.Rates.Arithmetic
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ)

/-- Exact gain comparison for the actual optimized signed source. -/
theorem eventually_multiplicative_pivot_comparison (hpadding : 0 ≤ padding) {β κ : ℝ}
    :
    ∀ᶠ Y in atTop,
      (multiplicativePivotData d padding bottom β κ).actualMeanPivotCount Y
        (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeCountMean d padding bottom β κ Y +
        ((Fintype.card (multiplicativeDilation d padding Y) * multiplicativeLPrime d padding Y : ℕ) : ℝ) *
          (8 / multiplicativeLambda d padding Y ^ (4 : ℕ)) := by
  let C := multiplicativePivotData d padding bottom β κ
  have hparam := multiplicative_pivot_data_parameter d padding bottom β κ
  filter_upwards [eventually_multiplicative_model d padding hpadding,
    multiplicative_forward_model_bound d padding hpadding _ (fun _ _ _ _ _ => 0),
    two_Q_le_N_eventually d]
      with Y hK hTV hN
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

/-- Exact gain comparison for the actual optimized signed source. -/
theorem eventually_multiplicative_gain_comparison (hpadding : 0 ≤ padding) {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop,
      actualCubeMeanGain d (multiplicativePivotData d padding bottom β κ) Y
        (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d (multiplicativeAngle a β) Y) ≤
      multiplicativeGainMean d padding bottom β κ Y +
        ((Fintype.card (multiplicativeDilation d padding Y) : ℝ) * multiplicativeLPrime d padding Y *
          (8 / multiplicativeLambda d padding Y ^ (4 : ℕ))) *
            Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 := by
  filter_upwards [eventually_multiplicative_pivot_comparison (β := β) (κ := κ) d padding bottom hpadding,
    eventually_multiplicative_theta d padding bottom hβ hκ] with Y hcount hθ
  have hg : 0 ≤ Real.log (1 / multiplicativeTheta d padding bottom β κ Y) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2])))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hcount hg
  rw [multiplicative_gain_mean_eq_count]
  have htheta : (multiplicativePivotData d padding bottom β κ).theta Y =
      multiplicativeTheta d padding bottom β κ Y := rfl
  simpa only [actualCubeMeanGain, htheta, add_mul, mul_div_assoc, Nat.cast_mul] using hh

/-- Q5: the actual complete signed source retains the
optimized entropy gain, including the cost of changing couplings. -/
theorem exists_multiplicative_gain_mean_rate (hpadding : 0 ≤ padding)
    {β κ : ℝ} (hbottom : 0 < bottom) (hβ : 1 < β) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*multiplicativeAngle a β))*bottom) :
    ∃ Cgain : ℝ, 0 < Cgain ∧ ∀ᶠ Y in atTop,
      (1-Cgain*budgetWeight (nu d Y)) *
        ((Fintype.card (multiplicativeDilation d padding Y) : ℝ) *
          multiplicativeEll d padding Y * logb 2 β) ≤
        multiplicativeGainMean d padding bottom β κ Y := by
  obtain ⟨Cg,hCg,hforward⟩ := multiplicative_forward_gain_rate d padding hpadding
    hbottom hβ hκ hlarge
  obtain ⟨Cp,hCp,hpenalty⟩ := coupling_gain_penalty_rate d padding bottom hβ hκ
  refine ⟨Cg+Cp,by positivity,?_⟩
  filter_upwards [hforward,hpenalty,
    eventually_multiplicative_gain_comparison d padding bottom hpadding hβ hκ,
    eventually_multiplicative_theta d padding bottom hβ hκ,
    eventually_readingLength_le_four_ell d padding hpadding,
    d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hf hp hc ht hJ hL
  let M : ℝ := Fintype.card (multiplicativeDilation d padding Y)
  let L : ℝ := multiplicativeEll d padding Y
  let cap : ℝ := M*L*logb 2 β
  have hM : 0 < M := by
    apply Nat.cast_pos.mpr
    rw [Fintype.card_coe,Nat.card_Ioc]
    have hd := D_pos d Y
    change 0 < D d Y - D d Y / 2
    omega
  have hL' : 0 < L := Nat.cast_pos.mpr hL
  have hlog : 0 < logb 2 β := by
    rw [logb]
    exact div_pos (log_pos hβ) (log_pos (by norm_num))
  have hcap : 0 < cap := mul_pos (mul_pos hM hL') hlog
  have hcost := LambertDigits.Normality.Divergence.Pisot.normalized_two_couplings_cost_le hβ
    ⟨ht.1,ht.2.le⟩ hM hL' hJ (lambdaValue := multiplicativeLambda d padding Y)
  have hc' := div_le_div_of_nonneg_right hc hcap.le
  rw [add_div] at hc'
  have hf' : 1-Cg*budgetWeight (nu d Y) ≤
      actualCubeMeanGain d (multiplicativePivotData d padding bottom β κ) Y
        (multiplicativeAngle a β) (vbar d Y) (L0 d bottom Y)
        (atomK d bottom κ Y) (reserveThreshold d (multiplicativeAngle a β) Y) / cap :=
    (le_div_iff₀ hcap).mpr hf
  have htogether : 1-Cg*budgetWeight (nu d Y) ≤
      multiplicativeGainMean d padding bottom β κ Y / cap + Cp*budgetWeight (nu d Y) :=
    hf'.trans (hc'.trans (add_le_add le_rfl (hcost.trans hp)))
  have hr : 1-(Cg+Cp)*budgetWeight (nu d Y) ≤
      multiplicativeGainMean d padding bottom β κ Y/cap := by linarith
  exact (le_div_iff₀ hcap).mp hr

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.exists_multiplicative_gain_mean_rate
