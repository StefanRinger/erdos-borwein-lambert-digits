import LambertDigits.Pisot.Rates.SignedForwardGain
import LambertDigits.Pisot.Rates.SignedGainPenalty
import LambertDigits.Pisot.Rates.SignedGainComparison

/-! Explicit complete gain of the actual signed Pisot source. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle actualCubeMeanGain)
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology BigOperators
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {a : ℕ}

/-- `thm:rate-pisot`: the literal complete gain-loss constant.
-/
def signedGainConstant (a : ℕ) (bottom β κ : ℝ) : ℝ :=
  signedForwardGainConstant a bottom β κ + signedPenaltyConstant a β κ

/-- The displayed gain constant is positive for the admitted inputs. -/
theorem signedGainConstant_pos (d : MStarDataDiv a) {bottom β κ : ℝ}
    (hb : 0 < bottom) (hβ : 1 < β) (hk : 0 < κ) :
    0 < signedGainConstant a bottom β κ := by
  have ha := LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_pos d hβ
  have hla : 0 < log (a:ℝ) := log_pos (by exact_mod_cast (show 1<a by have := d.two_le_a; omega))
  have hlβ := log_pos hβ
  have hc := centralPoissonConstant_pos
  have hr := paperReserveConstant_pos ha
  have hm := membershipConstant_pos (K:=bottom) (by norm_num : (0:ℝ) ≤ 30)
  have hs : 0 < coverageStepConstant a bottom κ := by unfold coverageStepConstant; positivity
  have hl : 0 < coverageLossConstant a bottom κ (multiplicativeAngle a β) := by
    unfold coverageLossConstant
    positivity
  have hg := gainErrorConstant_pos d (C:=paperAtomConstant (multiplicativeAngle a β) κ
    (paperReserveConstant (multiplicativeAngle a β))) hb.le hk
  unfold signedGainConstant signedForwardGainConstant signedPenaltyConstant
  positivity

/-- `thm:rate-pisot`: the actual complete signed source has explicit quantitative gain.
-/
theorem signed_gain_mean_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom) (hβ : 1 < β) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*multiplicativeAngle a β))*bottom)
    (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ ≤ lambda d Y) :
    (1-signedGainConstant a bottom β κ*budgetWeight (nu d Y))*
      ((Fintype.card (multiplicativeDilation d padding Y):ℝ)*multiplicativeEll d padding Y*logb 2 β) ≤
      multiplicativeGainMean d padding bottom β κ Y := by
  let Cg := signedForwardGainConstant a bottom β κ
  let Cp := signedPenaltyConstant a β κ
  have hf := signed_forward_gain_of_mass d hpadding hbottom hβ hκ hlarge Y hmass
  have hp := signed_coupling_penalty_of_mass d hβ hκ Y hmass
  have hc := signed_gain_comparison_of_mass d padding bottom hpadding hbottom hβ hκ Y hmass
  have ht := signed_theta_range_of_mass d hbottom hβ hκ Y hmass
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hJ := signed_reading_length_le_four_ell d hpadding Y hs
  have hL : 0 < multiplicativeEll d padding Y := lt_of_lt_of_le (by decide : 0 < 2) (word_length_ge_two d Y)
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

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signedGainConstant_pos
#print axioms LambertDigits.Pisot.Rates.signed_gain_mean_of_mass
