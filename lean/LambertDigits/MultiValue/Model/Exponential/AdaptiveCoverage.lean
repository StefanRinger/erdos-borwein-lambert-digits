import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverageCells
import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverageRates
import LambertDigits.MultiValue.Model.Exponential.GlobalCoverage

/-! # Closed global card coverage for the actual adaptive full source

The same concrete
selection supplies the score in the actual finite remainder coupling.
No coverage, occupancy, local mass, membership or rate premise remains.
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
theorem adaptive_actualMeanPivotCount_lower {B : ℕ} (h : C.PaperParameters B) (hB : 2 ≤ B)
    (hcoeff : C.CoefficientIdentity) (p : WindowPivot d) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      p.coverageCountLower B κ A Y ≤
        C.actualMeanPivotCount Y (p.selection B κ Y) * p.blockStep κ Y /
          ((Fintype.card (C.Dilation Y) : ℝ) * p.angle B Y * d.wordLengthNat Y) := by
  obtain ⟨A, hA, hcells⟩ := C.adaptive_cell_coverage_mean h hB hcoeff p κ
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
  have htotal : 0 ≤ (p.selection B κ Y).totalMean (C.mean Y) := by
    rw [hmeanfun]
    exact p.selection_totalMean_nonneg B κ Y
  have hL' : 0 < C.L Y := by rw [h.L_eq]; exact hL
  have hrows : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc, h.D_eq]
    have hd := d.dilationNat_pos Y
    omega
  have hh := C.actualMeanPivotCount_normalized_lower Y (p.selection B κ Y)
    hQ hN (p.angle_pos hB Y) htotal hH hL' hrows
    (varrho d Y) (p.reserveConstant B) (MembershipParameters.memberOutBound d A Y)
    (p.coverageModelLoss B Y)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y)
    (p.reserveConstant_pos hB) hp rfl hc
  have hcellEq : C.actualCellNumbers Y (p.selection B κ Y) =
      paperCellNumbers (p.angle B Y)
        ((p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)))
        (d.wordLengthNat Y) (p.cellH Y) := by
    unfold actualCellNumbers
    rw [hmeanfun, h.L_eq]
    rfl
  rw [Fintype.card_coe, hcellEq, h.L_eq] at hh
  exact hh

end ModelData

/-- exact conversion from the selected full-card
count to its information score, with the true changing logarithmic angle.
-/
theorem adaptive_selectedPaperData_score_lower (d : MultiValueData a) {B : ℕ} (hB : 2 ≤ B)
    (p : WindowPivot d) (κ : ℝ) (theta : ℕ → ℝ) (Y : ℕ) (F : ℝ)
    (hL : 0 < d.wordLengthNat Y) (htheta : 0 < theta Y ∧ theta Y < 1)
    (hcount : F ≤ (neutralPaperData d B theta).actualMeanPivotCount Y (p.selection B κ Y) *
      p.blockStep κ Y /
        ((Fintype.card ((neutralPaperData d B theta).Dilation Y) : ℝ) *
          p.angle B Y * d.wordLengthNat Y)) :
    F * (log (1 / theta Y) / (p.blockStep κ Y * log (p.base Y))) ≤
      (selectedPaperData d B theta (p.selection B κ)).meanScore Y /
        (selectedPaperData d B theta (p.selection B κ)).capacity B Y := by
  have hlogB : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlogTheta : 0 ≤ log (1 / theta Y) :=
    log_nonneg ((le_div_iff₀ htheta.1).mpr (by linarith [htheta.2]))
  have hstep := p.blockStep_pos κ Y
  have hbase := p.log_base_pos Y
  have hgain : 0 ≤ log (1 / theta Y) / (p.blockStep κ Y * log (p.base Y)) := by positivity
  have hh := mul_le_mul_of_nonneg_right hcount hgain
  rw [selectedPaperData_meanScore]
  have hM : 0 < (Ioc (d.dilationNat Y / 2) (d.dilationNat Y)).card := by
    rw [Nat.card_Ioc]
    have hd := d.dilationNat_pos Y
    omega
  have hMr : (0 : ℝ) < (Ioc (d.dilationNat Y / 2) (d.dilationNat Y)).card := Nat.cast_pos.mpr hM
  have hLr : (0 : ℝ) < d.wordLengthNat Y := Nat.cast_pos.mpr hL
  have hcard : Fintype.card ((neutralPaperData d B theta).Dilation Y) =
      (Ioc (d.dilationNat Y / 2) (d.dilationNat Y)).card := Fintype.card_coe _
  rw [hcard] at hh
  change F * (log (1 / theta Y) / (p.blockStep κ Y * log (p.base Y))) ≤
    ((neutralPaperData d B theta).actualMeanPivotCount Y (p.selection B κ Y) * log (1 / theta Y)) /
      (((Ioc (d.dilationNat Y / 2) (d.dilationNat Y)).card : ℝ) * d.wordLengthNat Y * log B)
  convert hh using 1
  unfold WindowPivot.angle
  field_simp [hstep.ne', hbase.ne', hMr.ne', hLr.ne', hlogB.ne']

/-- Closed card coverage
for the literal full-vector construction and any positive atom constant.
-/
theorem cardCoverage_adaptive_selectedPaperData (d : MultiValueData a) {B : ℕ} (hB : 2 ≤ B)
    (p : WindowPivot d) {κ atomConstant : ℝ} (hκ : 0 < κ) (hc : 0 < atomConstant) :
    (selectedPaperData d B (p.atomTheta κ atomConstant) (p.selection B κ)).CardCoverage B := by
  let theta := p.atomTheta κ atomConstant
  let C := neutralPaperData d B theta
  have htheta := p.atomTheta_between_zero_one_eventually hκ hc
  have hparam : C.PaperParameters B := paperData_parameters d B theta (zeroPaperSelection d B theta)
  have hcoeff : C.CoefficientIdentity :=
    (paperData_arithmetic_inputs d hB theta (zeroPaperSelection d B theta) htheta).1
  obtain ⟨A, hA, hcount⟩ := C.adaptive_actualMeanPivotCount_lower hparam hB hcoeff p κ
  apply ModelData.cardCoverage_of_meanScore_lower _ B
    (p.coverageScoreLower B κ A atomConstant)
    (p.coverageScoreLower_tendsto_one hB hκ hA hc)
  filter_upwards [hcount, htheta, d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hY hθ hL
  exact adaptive_selectedPaperData_score_lower d hB p κ theta Y
    (p.coverageCountLower B κ A Y) hL hθ hY

#print axioms ModelData.adaptive_actualMeanPivotCount_lower
#print axioms adaptive_selectedPaperData_score_lower
#print axioms cardCoverage_adaptive_selectedPaperData

end LambertDigits.MultiValue.Model.Exponential
