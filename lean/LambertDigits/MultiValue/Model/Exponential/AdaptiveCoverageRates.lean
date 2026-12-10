import LambertDigits.MultiValue.Model.Exponential.CoverageErrors
import LambertDigits.MultiValue.Model.Exponential.AdaptiveMeanScales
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

def coverageBottomFraction (B : ℕ) (κ : ℝ) (Y : ℕ) : ℝ :=
  ((paperCellNumbers (p.angle B Y)
      ((p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)))
      (d.wordLengthNat Y) (p.cellH Y)).card : ℝ) * (p.selection B κ Y).blocks *
    p.blockStep κ Y / (p.angle B Y * d.wordLengthNat Y)

def coverageModelLoss (B Y : ℕ) : ℝ :=
  fullCoverageModelLoss (p.angleMax B) (fullCardLocalConstant p.varianceConstant)
    (varrho d Y) (p.cellH Y) (L0 d Y)

def coverageMaskLoss (B : ℕ) (κ A : ℝ) (Y : ℕ) : ℝ :=
  fullCoverageMaskLoss (p.reserveConstant B) (MembershipParameters.memberOutBound d A Y)
    (varrho d Y) (p.blockStep κ Y)

def coverageCountLower (B : ℕ) (κ A : ℝ) (Y : ℕ) : ℝ :=
  p.coverageBottomFraction B κ Y * (1 - p.coverageModelLoss B Y) -
    p.coverageMaskLoss B κ A Y / p.angle B Y

def coverageScoreLower (B : ℕ) (κ A atomConstant : ℝ) (Y : ℕ) : ℝ :=
  p.coverageCountLower B κ A Y *
    (log (1 / p.atomTheta κ atomConstant Y) / (p.blockStep κ Y * log (p.base Y)))

theorem blockStep_pos (κ : ℝ) (Y : ℕ) : 0 < p.blockStep κ Y :=
  add_pos_of_pos_of_nonneg (p.atomK_pos κ Y) (Nat.cast_nonneg _)

/-- the two exact full-cell and full-block
roundings cover an asymptotically full proportion of the word.
-/
theorem coverageBottomFraction_tendsto_one {B : ℕ} (hB : 2 ≤ B) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (p.coverageBottomFraction B κ) atTop (𝓝 1) := by
  apply full_bottom_fraction_tendsto_one
    (p.angle B) (fun Y => (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)))
    (p.blockStep κ) d.wordLengthNat p.cellH (p.angleMin_pos hB)
    (Eventually.of_forall (fun Y => (p.angle_bounds hB Y).1))
    (Eventually.of_forall (p.selection_totalMean_nonneg B κ))
    (d.wordLengthNat_tendsto.eventually_gt_atTop 0)
    (p.cellH_tendsto.eventually_gt_atTop 0)
    (Eventually.of_forall (p.blockStep_pos κ))
    (p.selection_totalMean_div_wordLength_tendsto_zero B κ)
    p.cellH_div_wordLength_tendsto_zero (p.blockStep_div_cellH_tendsto_zero hκ)

theorem coverageModelLoss_tendsto_zero {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (p.coverageModelLoss B) atTop (𝓝 0) :=
  fullCoverageModelLoss_tendsto_zero (varrho d) (fun Y => (p.cellH Y : ℝ))
    (fun Y => (L0 d Y : ℝ)) (p.angleMax_pos hB) (fullCardLocalConstant_pos _)
    p.varrho_mul_cellH_tendsto
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_mul_L0_tendsto d.majorantModel)

theorem coverageMaskLoss_tendsto_zero (B : ℕ) {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (p.coverageMaskLoss B κ A) atTop (𝓝 0) :=
  fullCoverageMaskLoss_tendsto_zero (MembershipParameters.memberOutBound d A) (varrho d)
    (p.blockStep κ) (p.reserveConstant B)
    (MembershipParameters.memberOutBound_mul_varrho_step_tendsto_zero d hA
      (p.blockStep κ) (p.blockStep_le_nu_eventually hκ))
    (MembershipParameters.memberOutBound_tendsto_zero d hA)

theorem coverageMaskLoss_nonneg_eventually {B : ℕ} (hB : 2 ≤ B) (κ : ℝ) {A : ℝ}
    (hA : 0 ≤ A) : ∀ᶠ Y in atTop, 0 ≤ p.coverageMaskLoss B κ A Y := by
  filter_upwards [MembershipParameters.memberOutBound_nonneg_eventually d hA] with Y hp
  have hr := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y
  have hs := p.blockStep_pos κ Y
  have hc := p.reserveConstant_pos hB
  unfold coverageMaskLoss fullCoverageMaskLoss
  positivity

/-- the actual normalized full-card count
lower bound tends to one with every finite adaptive pivot choice.
-/
theorem coverageCountLower_tendsto_one {B : ℕ} (hB : 2 ≤ B) {κ A : ℝ}
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    Tendsto (p.coverageCountLower B κ A) atTop (𝓝 1) := by
  have hmask := vanishing_div_angle (p.coverageMaskLoss B κ A) (p.angle B)
    (p.angleMin_pos hB) (p.coverageMaskLoss_tendsto_zero B hκ hA)
    (p.coverageMaskLoss_nonneg_eventually hB κ hA)
    (Eventually.of_forall (fun Y => (p.angle_bounds hB Y).1))
  unfold coverageCountLower
  simpa only [one_mul, sub_zero] using
    ((p.coverageBottomFraction_tendsto_one hB hκ).mul
      ((p.coverageModelLoss_tendsto_zero hB).const_sub 1)).sub hmask

theorem coverageScoreLower_tendsto_one {B : ℕ} (hB : 2 ≤ B) {κ A atomConstant : ℝ}
    (hκ : 0 < κ) (hA : 0 ≤ A) (hc : 0 < atomConstant) :
    Tendsto (p.coverageScoreLower B κ A atomConstant) atTop (𝓝 1) := by
  unfold coverageScoreLower
  simpa only [one_mul] using
    (p.coverageCountLower_tendsto_one hB hκ hA).mul (p.gain_ratio_tendsto_one hκ hc)

#print axioms coverageCountLower_tendsto_one
#print axioms coverageScoreLower_tendsto_one

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
