import LambertDigits.Rates.Pisot.Arithmetic.Coverage
import LambertDigits.Rates.Pisot.Arithmetic.PivotRecord
import LambertDigits.Rates.Pisot.Arithmetic.ForwardCoefficients
import LambertDigits.Rates.CoverageRate
import LambertDigits.Normality.Divergence.Pisot.TorusGain

/-! # Quantitative gain of the actual optimized forward card selection -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Normality.Divergence.Pisot (multiplicativeAngle multiplicative_angle_pos actualCubeMeanGain)
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- The actual forward gain has the true real-base entropy normalization. -/
theorem forwardGain_normalization (d : MStarDataDiv a) (padding bottom : ℝ)
    {β : ℝ} (hβ : 1 < β) (κ : ℝ) (Y : ℕ)
    (hstep : 0 < atomK d bottom κ Y + L0 d bottom Y) :
    let C := multiplicativePivotData d padding bottom β κ
    actualCubeMeanGain d C Y (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y) (reserveThreshold d (multiplicativeAngle a β) Y) /
      ((Fintype.card (C.Dilation Y) : ℝ) * ell d Y * logb 2 β) =
    (C.actualMeanPivotCount Y (multiplicativeAngle a β) (vbar d Y)
      (L0 d bottom Y) (atomK d bottom κ Y) (reserveThreshold d (multiplicativeAngle a β) Y) *
        (atomK d bottom κ Y + L0 d bottom Y : ℕ) /
          ((Fintype.card (C.Dilation Y) : ℝ) * ell d Y)) *
      (selectedGainRatio d (multiplicativeTheta d padding bottom β κ) bottom (atomK d bottom κ) Y /
        multiplicativeAngle a β) := by
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hlβ := log_pos hβ
  have htwo : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hs : (atomK d bottom κ Y + L0 d bottom Y : ℝ) ≠ 0 := by exact_mod_cast hstep.ne'
  dsimp only
  simp only [actualCubeMeanGain, selectedGainRatio, logb, multiplicativeAngle]
  change _ * log (1 / multiplicativeTheta d padding bottom β κ Y) / log 2 / _ = _
  field_simp
  <;> ring

/-- Q5: the genuine selected forward source has the
optimized quantitative entropy gain. -/
theorem multiplicative_forward_gain_rate (d : MStarDataDiv a)
    (padding : ℝ) (hpadding : 0 ≤ padding) {bottom β κ : ℝ}
    (hbottom : 0 < bottom) (hβ : 1 < β) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * multiplicativeAngle a β)) * bottom) :
    ∃ Cgain : ℝ, 0 < Cgain ∧ ∀ᶠ Y in atTop,
      let C := multiplicativePivotData d padding bottom β κ
      (1 - Cgain * budgetWeight (nu d Y)) *
        ((Fintype.card (C.Dilation Y) : ℝ) * ell d Y * logb 2 β) ≤
      actualCubeMeanGain d C Y (multiplicativeAngle a β) (vbar d Y)
        (L0 d bottom Y) (atomK d bottom κ Y) (reserveThreshold d (multiplicativeAngle a β) Y) := by
  let C := multiplicativePivotData d padding bottom β κ
  let angle := multiplicativeAngle a β
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let θ := multiplicativeTheta d padding bottom β κ
  have ha : 0 < angle := multiplicative_angle_pos d hβ
  have hCθ : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  have hgain := gain_ratio_error_eventually d hbottom.le hκ hCθ
  have hGpos := gainErrorConstant_pos d (C := Cθ) hbottom.le hκ
  have hsmall : ∀ᶠ Y in atTop, gainErrorConstant a bottom κ Cθ * budgetWeight (nu d Y) ≤ 1 := by
    have hl := (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul (gainErrorConstant a bottom κ Cθ)
    simpa only [mul_zero, Function.comp_apply] using
      hl.eventually_le_const (by norm_num : gainErrorConstant a bottom κ Cθ * 0 < (1 : ℝ))
  have hparam := multiplicative_pivot_data_parameter d padding bottom β κ
  obtain ⟨A,hA,hcover⟩ := actual_global_coverage_of_optimizedParameters C hparam hpadding ha
    (multiplicative_arithmetic_data_coefficients d padding _ _) hbottom
  let Cstep := 1 / (2 * κ * log a) + 4 * bottom + 5
  have hloga : 0 < log a := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hCstep : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  obtain ⟨Cc,hCc,hCrate⟩ := coverageLoss_le_budget_eventually d hA hbottom ha hlarge hCstep
    (blockStep_le_const_nu_eventually d hbottom.le hκ)
  refine ⟨gainErrorConstant a bottom κ Cθ + 2 * Cc / angle, by positivity, ?_⟩
  filter_upwards [hcover,hgain,hsmall,hCrate,(cellH_tendsto d).eventually_gt_atTop 0,
    (L0_tendsto d hbottom).eventually_gt_atTop 0,d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hc hg hs hr hH hL0 hell
  dsimp only
  let R := selectedGainRatio d θ bottom (atomK d bottom κ) Y
  have hR : 0 ≤ R ∧ R ≤ 2 := by
    have hh := abs_le.mp (hg.trans hs)
    change -1 ≤ 1-R ∧ 1-R ≤ 1 at hh
    constructor <;> linarith
  have hstep : 0 < atomK d bottom κ Y + L0 d bottom Y := by omega
  have hf := coverageCountLower_ge_explicit C Y (L0 d bottom Y) (atomK d bottom κ Y)
    (memberOutBound d A bottom Y) ha.le (mu_nonneg d Y) hell hH hstep
  have hrho : roughDensity (C.D Y) = varrho d Y := roughDensity_eq_varrho d Y
  have he : coverageNumericalLoss C Y angle (L0 d bottom Y) (atomK d bottom κ Y)
      (memberOutBound d A bottom Y) = coverageLoss d A bottom angle (atomK d bottom κ) Y := by
    simp only [coverageNumericalLoss, coverageLoss, hrho]
    rfl
  rw [he] at hf
  have hcount := hf.trans (hc (atomK d bottom κ Y))
  have hloss := coverageLoss_nonneg d hA ha bottom (atomK d bottom κ) Y
  have hm := mul_le_mul_of_nonneg_right hcount (div_nonneg hR.1 ha.le)
  have hnorm := forwardGain_normalization d padding bottom hβ κ Y hstep
  change (angle - coverageLoss d A bottom angle (atomK d bottom κ) Y) * (R/angle) ≤ _ at hm
  replace hm := hm.trans_eq hnorm.symm
  have hm' : (angle - coverageLoss d A bottom angle (atomK d bottom κ) Y) * (R/angle) =
      R - R*(coverageLoss d A bottom angle (atomK d bottom κ) Y/angle) := by field_simp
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
    have hcr' : 2*(coverageLoss d A bottom angle (atomK d bottom κ) Y/angle) ≤
        (2*Cc/angle)*budgetWeight (nu d Y) := by convert hcr using 1 <;> ring
    change R-R*(coverageLoss d A bottom angle (atomK d bottom κ) Y/angle) ≤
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

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_forward_gain_rate
