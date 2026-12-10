import LambertDigits.Normality.Divergence.Exponential.OverallMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowAssembly
import LambertDigits.Normality.Divergence.Exponential.CoverageErrors

/-!
# The finite global coverage sum on the actual coupled source

The exact cell expectations are summed over the actual full cells and
all dilations.  The disjoint actual read windows give sum K <= ell; the
whole normalization is then performed once, by the true row count.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ModelData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: lem:coverage (Lemma F.18), the actual global card count on the same coupled arithmetic source.
-/
theorem actualMeanPivotCount_lower_of_paperParameters {angle κ : ℝ} {B : ℕ}
    (hparam : C.PaperParameters B) (hB : 2 ≤ B)
    (hangle : 0 < angle) (hκ : 0 < κ) (hcoeff : C.CoefficientIdentity) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      ActiveParameters.coverageCountLower d angle κ A Y ≤
        C.actualMeanPivotCount Y angle (ActiveParameters.vbar d Y)
          (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
          (ActiveParameters.reserveThreshold d angle Y) *
            (ActiveParameters.blockStep d κ Y : ℝ) /
              ((Fintype.card (C.Dilation Y) : ℝ) * (ActiveParameters.ell d Y : ℝ)) := by
  obtain ⟨A, hA, hcover⟩ := C.actual_cell_coverage_mean_of_paperParameters
    hparam hB hangle hcoeff
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcover, ActiveParameters.AP_size_eventually d,
    ActiveParameters.vbar_lt_mu_eventually d,
    (ActiveParameters.cellH_tendsto d).eventually_gt_atTop 0,
    ActiveParameters.cellWindowLength_comparable_eventually d hangle,
    ActiveParameters.memberOutBound_nonneg_eventually d hA,
    (ActiveParameters.D_tendsto d).eventually_ge_atTop 1,
    (ActiveParameters.ell_tendsto d).eventually_gt_atTop 0]
    with Y hcover hAP hvbar hH hKb hp hD hL
  let H := ActiveParameters.cellH d Y
  let step := ActiveParameters.blockStep d κ Y
  let L0 := ActiveParameters.L0 d Y
  let k := ActiveParameters.atomK d κ Y
  let τ := ActiveParameters.reserveThreshold d angle Y
  let vbar := ActiveParameters.vbar d Y
  let rho := ActiveParameters.varrho d Y
  let pout := ActiveParameters.memberOutBound d A Y
  let I : ℝ := ((H / step : ℕ) : ℝ)
  let E := ActiveParameters.coverageModelLoss d angle Y
  let base : ℝ := I * (1 - E)
  let cost : ℝ := (1 + I / τ) * rho * pout
  let K : ↥(C.actualCellNumbers Y angle) → ℕ :=
    fun c => cellWindowLength angle (ActiveParameters.mu d Y) vbar H c
  let rowCount : ℝ := Fintype.card (C.Dilation Y)
  let cellCount : ℝ := Fintype.card ↥(C.actualCellNumbers Y angle)
  have hQ : 0 < C.Q Y := by rw [hparam.Q_eq]; exact ActiveParameters.Q_pos d Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [hparam.Q_eq, C.scale_eq_paper hparam] using hAP
  have hτ : 0 < τ := ActiveParameters.reserveThreshold_pos d hangle hH
  have hrho : 0 < rho := ActiveParameters.varrho_pos d Y
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hLr : (0 : ℝ) < ActiveParameters.ell d Y := Nat.cast_pos.mpr hL
  have hD' : 0 < C.D Y := by
    have hp : 1 ≤ C.D Y := by
      simpa only [hparam.D_eq, ActiveParameters.D] using hD
    omega
  have hrowCount : 0 < rowCount := by
    apply Nat.cast_pos.mpr
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨C.D Y, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩⟩
    exact Nat.div_lt_self hD' (by norm_num)
  have hcellEq : C.actualCellNumbers Y angle =
      paperCellNumbers angle (ActiveParameters.mu d Y) (ActiveParameters.ell d Y) H := by
    unfold actualCellNumbers
    rw [C.mean_eq_paper hparam, hparam.L_eq]
    rfl
  have hsumK : ∑ c : ↥(C.actualCellNumbers Y angle), K c ≤ ActiveParameters.ell d Y := by
    calc
      _ = ∑ c ∈ C.actualCellNumbers Y angle,
          cellWindowLength angle (ActiveParameters.mu d Y) vbar H c :=
        sum_coe_sort _ _
      _ = ∑ c ∈ paperCellNumbers angle (ActiveParameters.mu d Y)
          (ActiveParameters.ell d Y) H,
          cellWindowLength angle (ActiveParameters.mu d Y) vbar H c := by rw [hcellEq]
      _ ≤ _ := sum_cellWindowLength_le hangle (ActiveParameters.mu_nonneg d Y)
        (ActiveParameters.vbar_nonneg d Y) hvbar hH
  have hsumKr : (∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ)) ≤
      (ActiveParameters.ell d Y : ℝ) := by exact_mod_cast hsumK
  have hfull : cellCount * I = (ActiveParameters.fullBottomCount d angle κ Y : ℝ) := by
    dsimp only [cellCount]
    rw [Fintype.card_coe, hcellEq]
    simp only [ActiveParameters.fullBottomCount, ActiveParameters.fullCellCount,
      Nat.cast_mul, I, H, step]
  have hpoint (r : C.Dilation Y) (c : ↥(C.actualCellNumbers Y angle)) :
      base - cost * (K c : ℝ) ≤ C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hc := hcover k r c
    change I * (1 - 7 / ((K c : ℝ) * rho) -
      Real.exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / (H : ℝ))) -
        8 / (((K c : ℝ) * rho) * centralPoissonConstant)) -
      (1 + I / τ) * ((K c : ℝ) * rho) * pout ≤
        C.actualCellMean Y angle vbar L0 k τ (r, c) at hc
    have he := ActiveParameters.cell_model_loss_le d hangle hH (hKb vbar c).1
    have he' : 1 - E ≤ 1 - 7 / ((K c : ℝ) * rho) -
        Real.exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / (H : ℝ))) -
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) := by
      change 7 / ((K c : ℝ) * rho) +
        Real.exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / (H : ℝ))) +
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) ≤ E at he
      linarith
    have hmain := mul_le_mul_of_nonneg_left he' hI
    calc
      _ = I * (1 - E) - (1 + I / τ) * ((K c : ℝ) * rho) * pout := by
        dsimp only [base, cost]
        ring
      _ ≤ _ := sub_le_sub_right hmain _
      _ ≤ _ := hc
  have hrow (r : C.Dilation Y) :
      cellCount * base - cost * (ActiveParameters.ell d Y : ℝ) ≤
        ∑ c : ↥(C.actualCellNumbers Y angle), C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset ↥(C.actualCellNumbers Y angle))) =>
      hpoint r c)
    have he : (∑ c : ↥(C.actualCellNumbers Y angle), (base - cost * (K c : ℝ))) =
        cellCount * base - cost * ∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ) := by
      rw [sum_sub_distrib, sum_const, ← mul_sum]
      simp only [card_univ, nsmul_eq_mul, cellCount]
    rw [he] at hs
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsumKr hcost) _).trans hs
  have htotal : rowCount * (cellCount * base - cost * (ActiveParameters.ell d Y : ℝ)) ≤
      C.actualMeanPivotCount Y angle vbar L0 k τ := by
    rw [C.actualMeanPivotCount_eq_sum_cells Y angle vbar L0 k τ hQ hN]
    calc
      _ = ∑ _r : C.Dilation Y,
          (cellCount * base - cost * (ActiveParameters.ell d Y : ℝ)) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, rowCount]
      _ ≤ _ := sum_le_sum (fun r _ => hrow r)
  have hnorm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htotal (Nat.cast_nonneg step))
    (mul_nonneg hrowCount.le hLr.le)
  have hnorm' : ((ActiveParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
      (ActiveParameters.ell d Y : ℝ)) * (1 - E) - cost * step ≤
        C.actualMeanPivotCount Y angle vbar L0 k τ * step /
          (rowCount * (ActiveParameters.ell d Y : ℝ)) := by
    calc
      _ = (rowCount * (cellCount * base - cost * (ActiveParameters.ell d Y : ℝ))) *
          (step : ℝ) / (rowCount * (ActiveParameters.ell d Y : ℝ)) := by
        rw [← hfull]
        dsimp only [base]
        field_simp [hrowCount.ne', hLr.ne']
        <;> ring
      _ ≤ _ := hnorm
  have hmask : cost * step ≤ ActiveParameters.coverageMaskLoss d angle κ A Y :=
    ActiveParameters.mask_cost_le d hangle hH hp
  calc
    _ = ((ActiveParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
        (ActiveParameters.ell d Y : ℝ)) * (1 - E) -
          ActiveParameters.coverageMaskLoss d angle κ A Y := rfl
    _ ≤ ((ActiveParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
        (ActiveParameters.ell d Y : ℝ)) * (1 - E) - cost * step :=
      sub_le_sub_left hmask _
    _ ≤ _ := hnorm'

#check actualMeanPivotCount_lower_of_paperParameters
#print axioms actualMeanPivotCount_lower_of_paperParameters

end LambertDigits.Normality.Divergence.Exponential.ModelData
