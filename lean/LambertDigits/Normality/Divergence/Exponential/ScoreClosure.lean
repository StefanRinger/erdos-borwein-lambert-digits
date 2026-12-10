import LambertDigits.Normality.Divergence.Exponential.OverallMean
import LambertDigits.Normality.Divergence.Exponential.CoverageLimit
import LambertDigits.Normality.Divergence.Exponential.GlobalCoverage

/-! Exact conversion of retained-card count to the information score of
the very same selected finite protocol. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential

/-- Paper: lem:coverage (Lemma F.18), exact conversion of retained cards to information score.
-/
theorem selectedPaperData_score_lower {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (L0 k : ℕ → ℕ) (τ : ℕ → ℝ) (Y : ℕ) (S F : ℝ)
    (hS : 0 < S) (hL : 0 < ActiveParameters.ell d Y)
    (hD : 1 ≤ ActiveParameters.D d Y)
    (hθ : 0 < theta Y ∧ theta Y < 1)
    (hcount : F ≤
      (neutralPaperData d B theta).actualMeanPivotCount Y angle
        (vbar Y) (L0 Y) (k Y) (τ Y) * S /
        ((Fintype.card ((neutralPaperData d B theta).Dilation Y) : ℝ) *
          (ActiveParameters.ell d Y : ℝ))) :
    F * Real.log (1 / theta Y) / (S * Real.log B) ≤
      (selectedPaperData d B theta angle vbar L0 k τ).meanScore Y /
        (selectedPaperData d B theta angle vbar L0 k τ).capacity B Y := by
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlogθ : 0 ≤ Real.log (1 / theta Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  have hG : 0 ≤ Real.log (1 / theta Y) / (S * Real.log B) := by positivity
  have hh := mul_le_mul_of_nonneg_right hcount hG
  rw [selectedPaperData_meanScore]
  have hM : 0 < (Ioc (ActiveParameters.D d Y/2)
      (ActiveParameters.D d Y)).card := by
    rw [Nat.card_Ioc]
    omega
  have hMr : (0 : ℝ) < (Ioc (ActiveParameters.D d Y/2)
      (ActiveParameters.D d Y)).card := Nat.cast_pos.mpr hM
  have hLr : (0 : ℝ) < ActiveParameters.ell d Y := Nat.cast_pos.mpr hL
  change F * Real.log (1 / theta Y) / (S * Real.log B) ≤
    ((neutralPaperData d B theta).actualMeanPivotCount Y angle
      (vbar Y) (L0 Y) (k Y) (τ Y) * Real.log (1 / theta Y)) /
    (((Ioc (ActiveParameters.D d Y/2) (ActiveParameters.D d Y)).card : ℝ) *
      (ActiveParameters.ell d Y : ℝ) * Real.log B)
  change F * (Real.log (1 / theta Y) / (S * Real.log B)) ≤
    ((neutralPaperData d B theta).actualMeanPivotCount Y angle
      (vbar Y) (L0 Y) (k Y) (τ Y) * S /
      ((Fintype.card ((neutralPaperData d B theta).Dilation Y) : ℝ) *
        (ActiveParameters.ell d Y : ℝ))) *
      (Real.log (1 / theta Y) / (S * Real.log B)) at hh
  have hcard : Fintype.card ((neutralPaperData d B theta).Dilation Y) =
      (Ioc (ActiveParameters.D d Y/2) (ActiveParameters.D d Y)).card :=
    Fintype.card_coe _
  rw [hcard] at hh
  convert hh using 1 <;> field_simp [hS.ne', hMr.ne', hLr.ne', hlogB.ne']

/-- Paper: lem:coverage (Lemma F.18), global card coverage for the literal active data.
-/
theorem cardCoverage_selectedPaperData {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    (κ : ℝ) (hk : 0 < κ) :
    (selectedPaperData d B
      (ActiveParameters.atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
      (logRatio a B) (ActiveParameters.vbar d) (ActiveParameters.L0 d)
      (ActiveParameters.atomK d κ)
      (ActiveParameters.reserveThreshold d (logRatio a B))).CardCoverage B := by
  let angle := logRatio a B
  let theta := ActiveParameters.atomTheta d κ
    (paperAtomConstant angle κ (paperReserveConstant angle))
  let C := neutralPaperData d B theta
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hconstant := paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle)
  have hθ := ActiveParameters.atomTheta_between_zero_one_eventually d hk hconstant
  have hcoeff : C.CoefficientIdentity :=
    (paperData_arithmetic_inputs d hB theta (zeroPaperSelection d B theta) hθ).1
  have hparam : C.PaperParameters B :=
    paperData_parameters d B theta (zeroPaperSelection d B theta)
  obtain ⟨A,hA,hcount⟩ := C.actualMeanPivotCount_lower_of_paperParameters
    hparam hB hangle hk hcoeff
  apply ModelData.cardCoverage_of_meanScore_lower _ B
    (ActiveParameters.coverageScoreLower d B κ A)
    (ActiveParameters.coverageScoreLower_tendsto_one d hB hk hA)
  filter_upwards [hcount,hθ,(ActiveParameters.ell_tendsto d).eventually_gt_atTop 0,
    (ActiveParameters.L0_tendsto d).eventually_gt_atTop 0] with Y hc htheta hL hL0
  have hS : (0 : ℝ) < ActiveParameters.blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold ActiveParameters.blockStep
    omega
  exact selectedPaperData_score_lower d hB theta angle (ActiveParameters.vbar d)
    (ActiveParameters.L0 d) (ActiveParameters.atomK d κ)
    (ActiveParameters.reserveThreshold d angle) Y
    (ActiveParameters.blockStep d κ Y) (ActiveParameters.coverageCountLower d angle κ A Y)
    hS hL (ActiveParameters.D_pos d Y) htheta hc

#check selectedPaperData_score_lower
#print axioms selectedPaperData_score_lower
#check cardCoverage_selectedPaperData
#print axioms cardCoverage_selectedPaperData
end LambertDigits.Normality.Divergence.Exponential
