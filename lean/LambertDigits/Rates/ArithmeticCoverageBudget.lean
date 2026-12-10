import LambertDigits.Rates.ArithmeticCoverage
import LambertDigits.Rates.CoverageRounding

/-!
# Quantitative coverage deficit of the actual optimized source

Every finite selection loss is retained explicitly,
and the score is the original coupled retained-card score.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.ModelData
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

def coverageLoss (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (A K angle : ℝ)
    (k : ℕ → ℕ) (Y : ℕ) : ℝ :=
  (2 * mu d Y + 5 * (cellH d Y : ℝ)) / ell d Y +
    angle * (k Y + L0 d K Y : ℕ) / (cellH d Y : ℝ) +
      angle * coverageModelLoss angle (varrho d Y) (cellH d Y) (L0 d K Y) +
        coverageMaskLoss angle (varrho d Y) (memberOutBound d A K Y) (k Y + L0 d K Y)

def selectedGainRatio (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (theta : ℕ → ℝ)
    (K : ℝ) (k : ℕ → ℕ) (Y : ℕ) : ℝ :=
  log (1 / theta Y) / ((k Y + L0 d K Y : ℕ) * log a)

theorem coverageLoss_nonneg (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {A angle : ℝ} (hA : 0 ≤ A) (ha : 0 < angle) (K : ℝ) (k : ℕ → ℕ) (Y : ℕ) :
    0 ≤ coverageLoss d A K angle k Y := by
  have hm := mu_nonneg d Y
  have hr := varrho_pos d Y
  have hp := memberOutBound_nonneg d hA K Y
  have hc := centralPoissonConstant_pos
  have hres := paperReserveConstant_pos ha
  unfold coverageLoss coverageModelLoss coverageMaskLoss
  positivity

theorem selectedData_score_normalization (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) (K : ℝ) (k : ℕ → ℕ)
    {angle : ℝ} (ha : angle = log B / log a) (Y : ℕ)
    (hstep : 0 < k Y + L0 d K Y) :
    (selectedData d B theta angle (vbar d) (L0 d K) k (reserveThreshold d angle)).meanScore Y /
      (selectedData d B theta angle (vbar d) (L0 d K) k (reserveThreshold d angle)).capacity B Y =
      ((neutralData d B theta).actualMeanPivotCount Y angle (vbar d Y) (L0 d K Y) (k Y)
        (reserveThreshold d angle Y) * (k Y + L0 d K Y : ℕ) /
          ((Fintype.card ((neutralData d B theta).Dilation Y) : ℝ) * ell d Y)) *
            (selectedGainRatio d theta K k Y / angle) := by
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hlB : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hs : (k Y + L0 d K Y : ℕ) ≠ 0 := hstep.ne'
  rw [selectedData_meanScore]
  simp only [ModelData.capacity, ModelData.Dilation, Fintype.card_coe, selectedGainRatio]
  simp only [show (neutralData d B theta).D = D d from rfl]
  change _ / (((Ioc (D d Y / 2) (D d Y)).card : ℝ) * ell d Y * log B) = _
  rw [ha]
  field_simp
  <;> ring

/-- The arithmetic construction, its common center, its actual reserve,
and its actual member mask give the displayed quantitative coverage loss. -/
theorem selectedData_coverageDeficit_le_explicit (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (k : ℕ → ℕ) {angle : ℝ} (ha : angle = log B / log a)
    (hgain : ∀ᶠ Y in atTop, 0 ≤ selectedGainRatio d theta K k Y ∧
      selectedGainRatio d theta K k Y ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      (selectedData d B theta angle (vbar d) (L0 d K) k (reserveThreshold d angle)).coverageDeficit B Y ≤
        |1 - selectedGainRatio d theta K k Y| + 2 * coverageLoss d A K angle k Y / angle := by
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hlB : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hangle : 0 < angle := by rw [ha]; exact div_pos hlB hla
  let C := neutralData d B theta
  have h := neutralData_parameters d B theta
  obtain ⟨A,hA,hcover⟩ := actual_global_coverage_of_optimizedParameters C h hB hangle
    (neutralData_coefficient_identity d B theta) hK
  refine ⟨A,hA,?_⟩
  filter_upwards [hcover,hgain,(cellH_tendsto d).eventually_gt_atTop 0,
    (L0_tendsto d hK).eventually_gt_atTop 0,d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hc hg hH hL0 hell
  have hstep : 0 < k Y + L0 d K Y := by omega
  have hf := coverageCountLower_ge_explicit C Y (L0 d K Y) (k Y) (memberOutBound d A K Y)
    hangle.le (mu_nonneg d Y) hell hH hstep
  have hrho : roughDensity (C.D Y) = varrho d Y := roughDensity_eq_varrho d Y
  have he : coverageNumericalLoss C Y angle (L0 d K Y) (k Y) (memberOutBound d A K Y) =
      coverageLoss d A K angle k Y := by
    simp only [coverageNumericalLoss, coverageLoss, hrho]
    rfl
  rw [he] at hf
  have hcount := hf.trans (hc (k Y))
  have hloss := coverageLoss_nonneg d hA hangle K k Y
  have hG := div_nonneg hg.1 hangle.le
  have hm := mul_le_mul_of_nonneg_right hcount hG
  have hscore := selectedData_score_normalization d hB theta K k ha Y hstep
  change (angle - coverageLoss d A K angle k Y) *
      (selectedGainRatio d theta K k Y / angle) ≤
      ((neutralData d B theta).actualMeanPivotCount Y angle (vbar d Y) (L0 d K Y) (k Y)
        (reserveThreshold d angle Y) * (k Y + L0 d K Y : ℕ) /
          ((Fintype.card ((neutralData d B theta).Dilation Y) : ℝ) * ell d Y)) *
            (selectedGainRatio d theta K k Y / angle) at hm
  rw [← hscore] at hm
  have hmul := mul_le_mul_of_nonneg_right hg.2 (div_nonneg hloss hangle.le)
  have hratio : (angle - coverageLoss d A K angle k Y) *
      (selectedGainRatio d theta K k Y / angle) =
        selectedGainRatio d theta K k Y -
          selectedGainRatio d theta K k Y * (coverageLoss d A K angle k Y / angle) := by
    field_simp
  rw [hratio] at hm
  apply max_le
  · positivity
  · have habs := le_abs_self (1 - selectedGainRatio d theta K k Y)
    rw [mul_div_assoc]
    linarith

end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.selectedData_coverageDeficit_le_explicit
