import LambertDigits.MultiValue.Model.Pisot.AdaptiveCoverageCells
import LambertDigits.MultiValue.Model.Pisot.AdaptiveGain
import LambertDigits.MultiValue.Model.Exponential.GlobalCoverage

/-! # Exact binary gain from full-card coverage at a real base

the forward carrier uses B=2 for its arithmetic
window, but all cell geometry and information normalization use β.
-/

noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
  LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential
open AdaptiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}

namespace ModelData
variable (C : ModelData d)

/-- the actual normalized full-card count has
the explicit lower ratio whose limit is one.
-/
theorem real_adaptive_actualMeanPivotCount_lower (h : C.PaperParameters 2) {β : ℝ} (hβ : 1 < β)
    (hcoeff : C.CoefficientIdentity) (p : WindowPivot d) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      p.realCoverageCountLower β κ A Y ≤
        C.actualMeanPivotCount Y (p.realSelection β κ Y) * p.blockStep κ Y /
          ((Fintype.card (C.Dilation Y) : ℝ) * p.realAngle β Y * d.wordLengthNat Y) := by
  obtain ⟨A, hA, hcells⟩ := C.real_adaptive_cell_coverage_mean h hβ hcoeff p κ
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcells,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel,
    p.cellH_tendsto.eventually_gt_atTop 0, d.wordLengthNat_tendsto.eventually_gt_atTop 0,
    MembershipParameters.memberOutBound_nonneg_eventually d hA]
    with Y hc hAP hH hL hp
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact d.modulusNat_pos Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, C.scale_eq_actual h] using hAP
  have hmeanfun : C.mean Y = d.classWindowMass (Y : ℝ) :=
    funext (C.mean_eq_classWindowMass h Y)
  have htotal : 0 ≤ (p.realSelection β κ Y).totalMean (C.mean Y) := by
    rw [hmeanfun]
    exact p.realSelection_totalMean_nonneg β κ Y
  have hL' : 0 < C.L Y := by rw [h.L_eq]; exact hL
  have hrows : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc, h.D_eq]
    have hd := d.dilationNat_pos Y
    omega
  have hh := C.actualMeanPivotCount_normalized_lower Y (p.realSelection β κ Y)
    hQ hN (p.realAngle_pos hβ Y) htotal hH hL' hrows
    (varrho d Y) (p.realReserveConstant β) (MembershipParameters.memberOutBound d A Y)
    (p.realCoverageModelLoss β Y)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y)
    (p.realReserveConstant_pos hβ) hp rfl hc
  have hcellEq : C.actualCellNumbers Y (p.realSelection β κ Y) =
      paperCellNumbers (p.realAngle β Y)
        ((p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)))
        (d.wordLengthNat Y) (p.cellH Y) := by
    unfold actualCellNumbers
    rw [hmeanfun, h.L_eq]
    rfl
  rw [Fintype.card_coe, hcellEq, h.L_eq] at hh
  exact hh

end ModelData
/-- the binary gain of the actual coupled full-card count.
-/
def actualCubeMeanGain (C : ModelData d) (Y : ℕ) (P : SelectionParameters rank) : ℝ :=
  C.actualMeanPivotCount Y P * log (1 / C.theta Y) / log 2

/-- exact real-base entropy normalization of the count bound.
-/
theorem real_actualCubeMeanGain_lower (C : ModelData d) (h : C.PaperParameters 2)
    {β : ℝ} (hβ : 1 < β) (p : WindowPivot d) (κ : ℝ)
    (Y : ℕ) (F : ℝ) (hL : 0 < d.wordLengthNat Y)
    (htheta : 0 < C.theta Y ∧ C.theta Y < 1)
    (hcount : F ≤ C.actualMeanPivotCount Y (p.realSelection β κ Y) * p.blockStep κ Y /
      ((Fintype.card (C.Dilation Y) : ℝ) * p.realAngle β Y * d.wordLengthNat Y)) :
    F * (log (1 / C.theta Y) / (p.blockStep κ Y * log (p.base Y))) ≤
      actualCubeMeanGain C Y (p.realSelection β κ Y) /
        ((Fintype.card (C.Dilation Y) : ℝ) * d.wordLengthNat Y * Real.logb 2 β) := by
  have hlogBeta := log_pos hβ
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlogTheta : 0 ≤ log (1 / C.theta Y) :=
    log_nonneg ((le_div_iff₀ htheta.1).mpr (by linarith [htheta.2]))
  have hstep := p.blockStep_pos κ Y
  have hbase := p.log_base_pos Y
  have hgain : 0 ≤ log (1 / C.theta Y) / (p.blockStep κ Y * log (p.base Y)) := by positivity
  have hh := mul_le_mul_of_nonneg_right hcount hgain
  have hrows : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc, h.D_eq]
    have hd := d.dilationNat_pos Y
    omega
  have hMr : (0 : ℝ) < Fintype.card (C.Dilation Y) := Nat.cast_pos.mpr hrows
  have hLr : (0 : ℝ) < d.wordLengthNat Y := Nat.cast_pos.mpr hL
  convert hh using 1
  unfold actualCubeMeanGain Real.logb WindowPivot.realAngle
  field_simp [hstep.ne', hbase.ne', hMr.ne', hLr.ne', hlogBeta.ne', hlog2.ne']

/-- actual full-card coverage gives an explicit binary
entropy lower ratio tending to one, with no remaining coverage premise.
-/
theorem real_actualCubeMeanGain_lower_eventually (C : ModelData d)
    (h : C.PaperParameters 2) (hcoeff : C.CoefficientIdentity)
    {β : ℝ} (hβ : 1 < β) (p : WindowPivot d) {κ atomConstant : ℝ}
    (hκ : 0 < κ) (hc : 0 < atomConstant)
    (htheta : C.theta = p.atomTheta κ atomConstant) :
    ∃ A : ℝ, 0 ≤ A ∧
      Tendsto (p.realCoverageScoreLower β κ A atomConstant) atTop (𝓝 1) ∧
      ∀ᶠ Y in atTop,
        p.realCoverageScoreLower β κ A atomConstant Y ≤
          actualCubeMeanGain C Y (p.realSelection β κ Y) /
            ((Fintype.card (C.Dilation Y) : ℝ) * d.wordLengthNat Y * Real.logb 2 β) := by
  obtain ⟨A, hA, hcount⟩ := C.real_adaptive_actualMeanPivotCount_lower h hβ hcoeff p κ
  refine ⟨A, hA, p.realCoverageScoreLower_tendsto_one hβ hκ hA hc, ?_⟩
  have hθ : ∀ᶠ Y in atTop, 0 < C.theta Y ∧ C.theta Y < 1 := by
    rw [htheta]
    exact p.atomTheta_between_zero_one_eventually hκ hc
  filter_upwards [hcount, hθ, d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hcY hthetaY hL
  have hh := real_actualCubeMeanGain_lower C h hβ p κ Y
    (p.realCoverageCountLower β κ A Y) hL hthetaY hcY
  rw [htheta] at hh
  exact hh

#print axioms ModelData.real_adaptive_actualMeanPivotCount_lower
#print axioms real_actualCubeMeanGain_lower_eventually
end LambertDigits.MultiValue.Model.Exponential
