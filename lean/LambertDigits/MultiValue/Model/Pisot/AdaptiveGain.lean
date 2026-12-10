import LambertDigits.MultiValue.Model.Exponential.CoverageErrors
import LambertDigits.MultiValue.Model.Pisot.AdaptiveParameters
import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverageRates
import LambertDigits.MultiValue.Model.Exponential.AdaptiveStepScales

/-! # The complete coverage lower ratio tends to one

All error functions here
are the literal full-card occupancy, membership and rounding losses.
No convergence of the chosen independent class is needed.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

def realCoverageBottomFraction (β : ℝ) (κ : ℝ) (Y : ℕ) : ℝ :=
  ((paperCellNumbers (p.realAngle β Y)
      ((p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)))
      (d.wordLengthNat Y) (p.cellH Y)).card : ℝ) * (p.realSelection β κ Y).blocks *
    p.blockStep κ Y / (p.realAngle β Y * d.wordLengthNat Y)

def realCoverageModelLoss (β : ℝ) (Y : ℕ) : ℝ :=
  fullCoverageModelLoss (p.realAngleMax β) (fullCardLocalConstant p.varianceConstant)
    (varrho d Y) (p.cellH Y) (L0 d Y)

def realCoverageMaskLoss (β : ℝ) (κ A : ℝ) (Y : ℕ) : ℝ :=
  fullCoverageMaskLoss (p.realReserveConstant β) (MembershipParameters.memberOutBound d A Y)
    (varrho d Y) (p.blockStep κ Y)

def realCoverageCountLower (β : ℝ) (κ A : ℝ) (Y : ℕ) : ℝ :=
  p.realCoverageBottomFraction β κ Y * (1 - p.realCoverageModelLoss β Y) -
    p.realCoverageMaskLoss β κ A Y / p.realAngle β Y

def realCoverageScoreLower (β : ℝ) (κ A atomConstant : ℝ) (Y : ℕ) : ℝ :=
  p.realCoverageCountLower β κ A Y *
    (log (1 / p.atomTheta κ atomConstant Y) / (p.blockStep κ Y * log (p.base Y)))

/-- the two exact full-cell and full-block
roundings cover an asymptotically full proportion of the word.
-/
theorem realCoverageBottomFraction_tendsto_one {β : ℝ} (hβ : 1 < β) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (p.realCoverageBottomFraction β κ) atTop (𝓝 1) := by
  apply full_bottom_fraction_tendsto_one
    (p.realAngle β) (fun Y => (p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)))
    (p.blockStep κ) d.wordLengthNat p.cellH (p.realAngleMin_pos hβ)
    (Eventually.of_forall (fun Y => (p.realAngle_bounds hβ Y).1))
    (Eventually.of_forall (p.realSelection_totalMean_nonneg β κ))
    (d.wordLengthNat_tendsto.eventually_gt_atTop 0)
    (p.cellH_tendsto.eventually_gt_atTop 0)
    (Eventually.of_forall (p.blockStep_pos κ))
    (p.realSelection_totalMean_div_wordLength_tendsto_zero β κ)
    p.cellH_div_wordLength_tendsto_zero (p.blockStep_div_cellH_tendsto_zero hκ)

theorem realCoverageModelLoss_tendsto_zero {β : ℝ} (hβ : 1 < β) :
    Tendsto (p.realCoverageModelLoss β) atTop (𝓝 0) :=
  fullCoverageModelLoss_tendsto_zero (varrho d) (fun Y => (p.cellH Y : ℝ))
    (fun Y => (L0 d Y : ℝ)) (p.realAngleMax_pos hβ) (fullCardLocalConstant_pos _)
    p.varrho_mul_cellH_tendsto
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_mul_L0_tendsto d.majorantModel)

theorem realCoverageMaskLoss_tendsto_zero (β : ℝ) {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (p.realCoverageMaskLoss β κ A) atTop (𝓝 0) :=
  fullCoverageMaskLoss_tendsto_zero (MembershipParameters.memberOutBound d A) (varrho d)
    (p.blockStep κ) (p.realReserveConstant β)
    (MembershipParameters.memberOutBound_mul_varrho_step_tendsto_zero d hA
      (p.blockStep κ) (p.blockStep_le_nu_eventually hκ))
    (MembershipParameters.memberOutBound_tendsto_zero d hA)

theorem realCoverageMaskLoss_nonneg_eventually {β : ℝ} (hβ : 1 < β) (κ : ℝ) {A : ℝ}
    (hA : 0 ≤ A) : ∀ᶠ Y in atTop, 0 ≤ p.realCoverageMaskLoss β κ A Y := by
  filter_upwards [MembershipParameters.memberOutBound_nonneg_eventually d hA] with Y hp
  have hr := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hs := p.blockStep_pos κ Y
  have hc := p.realReserveConstant_pos hβ
  unfold realCoverageMaskLoss fullCoverageMaskLoss
  positivity

/-- the actual normalized full-card count
lower bound tends to one with every finite adaptive pivot choice.
-/
theorem realCoverageCountLower_tendsto_one {β : ℝ} (hβ : 1 < β) {κ A : ℝ}
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (p.realCoverageCountLower β κ A) atTop (𝓝 1) := by
  have hmask := vanishing_div_angle (p.realCoverageMaskLoss β κ A) (p.realAngle β)
    (p.realAngleMin_pos hβ) (p.realCoverageMaskLoss_tendsto_zero β hκ hA)
    (p.realCoverageMaskLoss_nonneg_eventually hβ κ hA)
    (Eventually.of_forall (fun Y => (p.realAngle_bounds hβ Y).1))
  unfold realCoverageCountLower
  simpa only [one_mul, sub_zero] using
    ((p.realCoverageBottomFraction_tendsto_one hβ hκ).mul
      ((p.realCoverageModelLoss_tendsto_zero hβ).const_sub 1)).sub hmask

theorem realCoverageScoreLower_tendsto_one {β : ℝ} (hβ : 1 < β) {κ A atomConstant : ℝ}
    (hκ : 0 < κ) (hA : 0 ≤ A) (hc : 0 < atomConstant) :
    Tendsto (p.realCoverageScoreLower β κ A atomConstant) atTop (𝓝 1) := by
  unfold realCoverageScoreLower
  simpa only [one_mul] using
    (p.realCoverageCountLower_tendsto_one hβ hκ hA).mul (p.gain_ratio_tendsto_one hκ hc)

#print axioms realCoverageCountLower_tendsto_one
#print axioms realCoverageScoreLower_tendsto_one

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
