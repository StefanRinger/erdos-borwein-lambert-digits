import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AssemblyMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageBound
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.GlobalCoverage

/-! Exact conversion of retained-card count to the information score of
the very same selected finite protocol. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology
namespace LambertDigits.Resonance.Geometry.Converse

theorem selectedPaperData_score_lower {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B)
    (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (L0 k : ℕ → ℕ) (τ : ℕ → ℝ) (Y : ℕ) (S F : ℝ)
    (hS : 0 < S) (hL : 0 < ExponentialParameters.ell Y)
    (hD : 1 ≤ ExponentialParameters.D Y)
    (hθ : 0 < theta Y ∧ theta Y < 1)
    (hcount : F ≤
      (neutralPaperData d B theta).actualMeanPivotCount Y angle
        (vbar Y) (L0 Y) (k Y) (τ Y) * S /
        ((Fintype.card ((neutralPaperData d B theta).Dilation Y) : ℝ) *
          (ExponentialParameters.ell Y : ℝ))) :
    F * Real.log (1 / theta Y) / (S * Real.log B) ≤
      (selectedPaperData d B theta angle vbar L0 k τ).meanScore Y /
        (selectedPaperData d B theta angle vbar L0 k τ).capacity B Y := by
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlogθ : 0 ≤ Real.log (1 / theta Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  have hG : 0 ≤ Real.log (1 / theta Y) / (S * Real.log B) := by positivity
  have hh := mul_le_mul_of_nonneg_right hcount hG
  rw [selectedPaperData_meanScore]
  have hM : 0 < (Ioc (ExponentialParameters.D Y/2)
      (ExponentialParameters.D Y)).card := by
    rw [Nat.card_Ioc]
    omega
  have hMr : (0 : ℝ) < (Ioc (ExponentialParameters.D Y/2)
      (ExponentialParameters.D Y)).card := Nat.cast_pos.mpr hM
  have hLr : (0 : ℝ) < ExponentialParameters.ell Y := Nat.cast_pos.mpr hL
  change F * Real.log (1 / theta Y) / (S * Real.log B) ≤
    ((neutralPaperData d B theta).actualMeanPivotCount Y angle
      (vbar Y) (L0 Y) (k Y) (τ Y) * Real.log (1 / theta Y)) /
    (((Ioc (ExponentialParameters.D Y/2) (ExponentialParameters.D Y)).card : ℝ) *
      (ExponentialParameters.ell Y : ℝ) * Real.log B)
  change F * (Real.log (1 / theta Y) / (S * Real.log B)) ≤
    ((neutralPaperData d B theta).actualMeanPivotCount Y angle
      (vbar Y) (L0 Y) (k Y) (τ Y) * S /
      ((Fintype.card ((neutralPaperData d B theta).Dilation Y) : ℝ) *
        (ExponentialParameters.ell Y : ℝ))) *
      (Real.log (1 / theta Y) / (S * Real.log B)) at hh
  have hcard : Fintype.card ((neutralPaperData d B theta).Dilation Y) =
      (Ioc (ExponentialParameters.D Y/2) (ExponentialParameters.D Y)).card :=
    Fintype.card_coe _
  rw [hcard] at hh
  convert hh using 1 <;> field_simp [hS.ne', hMr.ne', hLr.ne', hlogB.ne']

/-- The actual selected data satisfy global coverage; there is no
coverage, window, coupling or score premise left in this statement. -/
theorem charts_coverage_selected_paper_data {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B)
    (κ : ℝ) (hk : 0 < κ) :
    (selectedPaperData d B
      (ExponentialParameters.atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
      (logRatio a B) (ExponentialParameters.vbar d) ExponentialParameters.L0
      (ExponentialParameters.atomK d κ)
      (ExponentialParameters.reserveThreshold d (logRatio a B))).chartsCoverage B := by
  let angle := logRatio a B
  let theta := ExponentialParameters.atomTheta d κ
    (paperAtomConstant angle κ (paperReserveConstant angle))
  let C := neutralPaperData d B theta
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hconstant := paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle)
  have hθ := ExponentialParameters.atomTheta_between_zero_one_eventually d hk hconstant
  have hcoeff : C.coefficientsIdentity :=
    (paperData_actual_inputs d hB theta (zeroPaperSelection d B theta) hθ).1
  have hparam : C.PaperParameter (chosenTailExponent d) B :=
    paperData_parameters d B theta (zeroPaperSelection d B theta)
  obtain ⟨A,hA,hcount⟩ := C.actualMeanPivotCount_lower_of_paperParameters
    hparam (chosenTailExponent_valid d).1 hB hangle hk hcoeff
  apply ExponentialData.charts_coverage_of_mean_score_lower _ B
    (ExponentialParameters.coverageScoreLower d B κ A)
    (ExponentialParameters.coverageScoreLower_tendsto_one d hB hk hA)
  filter_upwards [hcount,hθ,ExponentialParameters.ell_tendsto.eventually_gt_atTop 0,
    ExponentialParameters.L0_tendsto.eventually_gt_atTop 0] with Y hc htheta hL hL0
  have hS : (0 : ℝ) < ExponentialParameters.blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold ExponentialParameters.blockStep
    omega
  exact selectedPaperData_score_lower d hB theta angle (ExponentialParameters.vbar d)
    ExponentialParameters.L0 (ExponentialParameters.atomK d κ)
    (ExponentialParameters.reserveThreshold d angle) Y
    (ExponentialParameters.blockStep d κ Y) (ExponentialParameters.coverageCountLower d angle κ A Y)
    hS hL (ExponentialParameters.D_pos Y) htheta hc

#print axioms selectedPaperData_score_lower
#print axioms charts_coverage_selected_paper_data
end LambertDigits.Resonance.Geometry.Converse
