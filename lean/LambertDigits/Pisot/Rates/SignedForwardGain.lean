import LambertDigits.Pisot.Rates.SignedCoverage
import LambertDigits.Rates.Pisot.Arithmetic.ForwardGain

/-! Explicit entropy gain for the actual forward selected cards. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle multiplicative_angle_pos actualCubeMeanGain)
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: the literal forward-gain loss coefficient.
-/
def signedForwardGainConstant (a : ℕ) (bottom β κ : ℝ) : ℝ :=
  gainErrorConstant a bottom κ
    (paperAtomConstant (multiplicativeAngle a β) κ (paperReserveConstant (multiplicativeAngle a β))) +
  2*coverageLossConstant a bottom κ (multiplicativeAngle a β)/(multiplicativeAngle a β)

/-- `thm:rate-pisot`: actual forward gain at every mass above the explicit threshold.
-/
theorem signed_forward_gain_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom) (hβ : 1 < β) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*multiplicativeAngle a β))*bottom)
    (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ ≤ lambda d Y) :
    let C := multiplicativePivotData d padding bottom β κ
    (1-signedForwardGainConstant a bottom β κ*budgetWeight (nu d Y))*
      ((Fintype.card (C.Dilation Y):ℝ)*ell d Y*logb 2 β) ≤
      actualCubeMeanGain d C Y (multiplicativeAngle a β) (vbar d Y) (L0 d bottom Y)
        (atomK d bottom κ Y) (reserveThreshold d (multiplicativeAngle a β) Y) := by
  let C := multiplicativePivotData d padding bottom β κ
  let angle := multiplicativeAngle a β
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let θ := multiplicativeTheta d padding bottom β κ
  let Cc := coverageLossConstant a bottom κ angle
  have ha : 0 < angle := multiplicative_angle_pos d hβ
  have hCθ : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  have hs : signedArithmeticMassThreshold d padding ≤ lambda d Y := (le_max_left _ _).trans hmass
  have har := signed_arithmetic_old_tests d padding Y hs
  have hν := signed_coverage_nu d padding bottom angle κ Y hmass
  obtain ⟨hHlo,hHhi,_⟩ := cell_height_bounds d 2 Y har
  have hnum := coverage_gain_of_nu d hbottom.le hκ hCθ Y hν hHlo hHhi
  have hg := hnum.1
  have hc := signed_global_coverage_of_mass d hpadding hbottom hβ Y hmass
  have hr := coverageLoss_le_budget_at d hbottom hκ hCθ ha hlarge Y hν
    (intensity_center_bounds d 2 Y har).2.1 hHlo hHhi
  have hH : 0 < cellH d Y := poissonCellHeight_pos_of_large
    (by have hh := (intensity_center_bounds d 2 Y har).2.2.1; linarith)
  have hL0 : 0 < L0 d bottom Y := by
    apply Nat.ceil_pos.mpr
    exact mul_pos (mul_pos hbottom (rpow_pos_of_pos (activeNu_pos d (Y:ℝ)) _))
      (log_pos (by have hh := nu_ge_198 d 2 Y har; linarith))
  have hell : 0 < ell d Y := lt_of_lt_of_le (by decide : 0 < 2) (word_length_ge_two d Y)
  dsimp only
  let R := selectedGainRatio d θ bottom (atomK d bottom κ) Y
  have hR : 0 ≤ R ∧ R ≤ 2 := hnum.2.2.1
  have hstep : 0 < atomK d bottom κ Y + L0 d bottom Y := by omega
  have hf := coverageCountLower_ge_explicit C Y (L0 d bottom Y) (atomK d bottom κ Y)
    (memberOutBound d 30 bottom Y) ha.le (mu_nonneg d Y) hell hH hstep
  have hrho : roughDensity (C.D Y) = varrho d Y := roughDensity_eq_varrho d Y
  have he : coverageNumericalLoss C Y angle (L0 d bottom Y) (atomK d bottom κ Y)
      (memberOutBound d 30 bottom Y) = coverageLoss d 30 bottom angle (atomK d bottom κ) Y := by
    simp only [coverageNumericalLoss, coverageLoss, hrho]
    rfl
  rw [he] at hf
  have hcount := hf.trans (hc (atomK d bottom κ Y))
  have hloss := coverageLoss_nonneg d (by norm_num : (0:ℝ) ≤ 30) ha bottom (atomK d bottom κ) Y
  have hm := mul_le_mul_of_nonneg_right hcount (div_nonneg hR.1 ha.le)
  have hnorm := forwardGain_normalization d padding bottom hβ κ Y hstep
  change (angle - coverageLoss d 30 bottom angle (atomK d bottom κ) Y) * (R/angle) ≤ _ at hm
  replace hm := hm.trans_eq hnorm.symm
  have hm' : (angle - coverageLoss d 30 bottom angle (atomK d bottom κ) Y) * (R/angle) =
      R - R*(coverageLoss d 30 bottom angle (atomK d bottom κ) Y/angle) := by field_simp
  rw [hm'] at hm
  have hmul := mul_le_mul_of_nonneg_right hR.2 (div_nonneg hloss ha.le)
  have hgr : |1-R| ≤ gainErrorConstant a bottom κ Cθ * budgetWeight (nu d Y) := hg
  have hcr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤2)) ha.le
  have hratio : 1 - (gainErrorConstant a bottom κ Cθ + 2*Cc/angle)*budgetWeight (nu d Y) ≤
      actualCubeMeanGain d C Y angle (vbar d Y) (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d angle Y) /
        ((Fintype.card (C.Dilation Y) : ℝ)*ell d Y*logb 2 β) := by
    have hab := le_abs_self (1-R)
    have hcr' : 2*(coverageLoss d 30 bottom angle (atomK d bottom κ) Y/angle) ≤
        (2*Cc/angle)*budgetWeight (nu d Y) := by convert hcr using 1 <;> ring
    change R-R*(coverageLoss d 30 bottom angle (atomK d bottom κ) Y/angle) ≤
      actualCubeMeanGain d C Y angle (vbar d Y) (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d angle Y) /
        ((Fintype.card (C.Dilation Y) : ℝ)*ell d Y*logb 2 β) at hm
    nlinarith [hmul.trans hcr']
  have hM : 0 < Fintype.card (C.Dilation Y) := by
    change 0 < Fintype.card ↥(Ioc (D d Y / 2) (D d Y))
    rw [Fintype.card_coe,Nat.card_Ioc]
    have hd := D_pos d Y
    change 0 < D d Y - D d Y / 2
    omega
  have hcap : 0 < (Fintype.card (C.Dilation Y) : ℝ)*ell d Y*logb 2 β := by
    have hlog : 0 < logb 2 β := by rw [logb]; exact div_pos (log_pos hβ) (log_pos (by norm_num))
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hell)) hlog
  exact (le_div_iff₀ hcap).mp hratio

/-- `thm:rate-pisot`: every actual finite gain is nonnegative at the explicit mass.
-/
theorem signed_gain_nat_nonneg_of_mass (d : MStarDataDiv a) {padding bottom β κ : ℝ}
    (hb : 0 < bottom) (hβ : 1 < β) (hk : 0 < κ) (Y : ℕ)
    (hmass : signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ ≤ lambda d Y) :
    ∀ s w e, 0 ≤ multiplicativeGainNat d padding bottom β κ Y s w e := by
  have hθ := signed_theta_range_of_mass d hb hβ hk Y hmass
  intro s w e
  have hlogθ : 0 ≤ log (1/multiplicativeTheta d padding bottom β κ Y) :=
    log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  unfold multiplicativeGainNat LambertDigits.Normality.Divergence.Exponential.ModelData.score
  apply div_nonneg _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hlogθ

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signed_forward_gain_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_gain_nat_nonneg_of_mass
