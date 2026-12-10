import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AssemblyMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowAssembly
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageError

/-!
# The finite global coverage sum on the actual coupled source

The exact cell expectations are summed over the actual full cells and
all dilations.  The disjoint actual read windows give sum K <= ell; the
whole normalization is then performed once, by the true row count.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem actualMeanPivotCount_lower_of_paperParameters {eta angle κ : ℝ} {B : ℕ}
    (hparam : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B)
    (hangle : 0 < angle) (hκ : 0 < κ) (hcoeff : C.coefficientsIdentity) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
      ExponentialParameters.coverageCountLower d angle κ A Y ≤
        C.actualMeanPivotCount Y angle (ExponentialParameters.vbar d Y)
          (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
          (ExponentialParameters.reserveThreshold d angle Y) *
            (ExponentialParameters.blockStep d κ Y : ℝ) /
              ((Fintype.card (C.Dilation Y) : ℝ) * (ExponentialParameters.ell Y : ℝ)) := by
  obtain ⟨A, hA, hcover⟩ := C.actual_cell_coverage_mean_of_paperParameters
    hparam heta hB hangle hcoeff
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcover, ExponentialParameters.AP_size_eventually,
    ExponentialParameters.vbar_lt_mu_eventually d,
    (ExponentialParameters.cellH_tendsto d).eventually_gt_atTop 0,
    ExponentialParameters.cellWindowLength_comparable_eventually d hangle,
    ExponentialParameters.memberOutBound_nonneg_eventually hA,
    ExponentialParameters.D_tendsto.eventually_ge_atTop 1,
    ExponentialParameters.ell_tendsto.eventually_gt_atTop 0]
    with Y hcover hAP hvbar hH hKb hp hD hL
  let H := ExponentialParameters.cellH d Y
  let step := ExponentialParameters.blockStep d κ Y
  let L0 := ExponentialParameters.L0 Y
  let k := ExponentialParameters.atomK d κ Y
  let τ := ExponentialParameters.reserveThreshold d angle Y
  let vbar := ExponentialParameters.vbar d Y
  let rho := ExponentialParameters.varrho Y
  let pout := ExponentialParameters.memberOutBound A Y
  let I : ℝ := ((H / step : ℕ) : ℝ)
  let E := ExponentialParameters.coverageModelLoss d angle Y
  let base : ℝ := I * (1 - E)
  let cost : ℝ := (1 + I / τ) * rho * pout
  let K : ↥(C.actualCellNumbers Y angle) → ℕ :=
    fun c => cellWindowLength angle (ExponentialParameters.mu d Y) vbar H c
  let rowCount : ℝ := Fintype.card (C.Dilation Y)
  let cellCount : ℝ := Fintype.card ↥(C.actualCellNumbers Y angle)
  have hQ : 0 < C.Q Y := by rw [hparam.Q_eq]; exact ExponentialParameters.Q_pos Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [hparam.Q_eq, C.scale_eq_paper hparam] using hAP
  have hτ : 0 < τ := ExponentialParameters.reserveThreshold_pos d hangle hH
  have hrho : 0 < rho := ExponentialParameters.varrho_pos Y
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hLr : (0 : ℝ) < ExponentialParameters.ell Y := Nat.cast_pos.mpr hL
  have hD' : 0 < C.D Y := by rw [hparam.D_eq]; omega
  have hrowCount : 0 < rowCount := by
    apply Nat.cast_pos.mpr
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨C.D Y, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩⟩
    exact Nat.div_lt_self hD' (by norm_num)
  have hcellEq : C.actualCellNumbers Y angle =
      paperCellNumbers angle (ExponentialParameters.mu d Y) (ExponentialParameters.ell Y) H := by
    unfold actualCellNumbers
    rw [C.mean_eq_paper hparam, hparam.L_eq]
    rfl
  have hsumK : ∑ c : ↥(C.actualCellNumbers Y angle), K c ≤ ExponentialParameters.ell Y := by
    calc
      _ = ∑ c ∈ C.actualCellNumbers Y angle,
          cellWindowLength angle (ExponentialParameters.mu d Y) vbar H c :=
        sum_coe_sort _ _
      _ = ∑ c ∈ paperCellNumbers angle (ExponentialParameters.mu d Y)
          (ExponentialParameters.ell Y) H,
          cellWindowLength angle (ExponentialParameters.mu d Y) vbar H c := by rw [hcellEq]
      _ ≤ _ := sum_cellWindowLength_le hangle (ExponentialParameters.mu_nonneg d Y)
        (ExponentialParameters.vbar_nonneg d Y) hvbar hH
  have hsumKr : (∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ)) ≤
      (ExponentialParameters.ell Y : ℝ) := by exact_mod_cast hsumK
  have hfull : cellCount * I = (ExponentialParameters.fullBottomCount d angle κ Y : ℝ) := by
    dsimp only [cellCount]
    rw [Fintype.card_coe, hcellEq]
    simp only [ExponentialParameters.fullBottomCount, ExponentialParameters.fullCellCount,
      Nat.cast_mul, I, H, step]
  have hpoint (r : C.Dilation Y) (c : ↥(C.actualCellNumbers Y angle)) :
      base - cost * (K c : ℝ) ≤ C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hc := hcover k r c
    change I * (1 - 7 / ((K c : ℝ) * rho) -
      Real.exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / (H : ℝ))) -
        8 / (((K c : ℝ) * rho) * centralPoissonConstant)) -
      (1 + I / τ) * ((K c : ℝ) * rho) * pout ≤
        C.actualCellMean Y angle vbar L0 k τ (r, c) at hc
    have he := ExponentialParameters.cell_model_loss_le d hangle hH (hKb vbar c).1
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
      cellCount * base - cost * (ExponentialParameters.ell Y : ℝ) ≤
        ∑ c : ↥(C.actualCellNumbers Y angle), C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset ↥(C.actualCellNumbers Y angle))) =>
      hpoint r c)
    have he : (∑ c : ↥(C.actualCellNumbers Y angle), (base - cost * (K c : ℝ))) =
        cellCount * base - cost * ∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ) := by
      rw [sum_sub_distrib, sum_const, ← mul_sum]
      simp only [card_univ, nsmul_eq_mul, cellCount]
    rw [he] at hs
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsumKr hcost) _).trans hs
  have htotal : rowCount * (cellCount * base - cost * (ExponentialParameters.ell Y : ℝ)) ≤
      C.actualMeanPivotCount Y angle vbar L0 k τ := by
    rw [C.actualMeanPivotCount_eq_sum_cells Y angle vbar L0 k τ hQ hN]
    calc
      _ = ∑ _r : C.Dilation Y,
          (cellCount * base - cost * (ExponentialParameters.ell Y : ℝ)) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, rowCount]
      _ ≤ _ := sum_le_sum (fun r _ => hrow r)
  have hnorm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htotal (Nat.cast_nonneg step))
    (mul_nonneg hrowCount.le hLr.le)
  have hnorm' : ((ExponentialParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
      (ExponentialParameters.ell Y : ℝ)) * (1 - E) - cost * step ≤
        C.actualMeanPivotCount Y angle vbar L0 k τ * step /
          (rowCount * (ExponentialParameters.ell Y : ℝ)) := by
    calc
      _ = (rowCount * (cellCount * base - cost * (ExponentialParameters.ell Y : ℝ))) *
          (step : ℝ) / (rowCount * (ExponentialParameters.ell Y : ℝ)) := by
        rw [← hfull]
        dsimp only [base]
        field_simp [hrowCount.ne', hLr.ne']
        <;> ring
      _ ≤ _ := hnorm
  have hmask : cost * step ≤ ExponentialParameters.coverageMaskLoss d angle κ A Y :=
    ExponentialParameters.mask_cost_le d hangle hH hp
  calc
    _ = ((ExponentialParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
        (ExponentialParameters.ell Y : ℝ)) * (1 - E) -
          ExponentialParameters.coverageMaskLoss d angle κ A Y := rfl
    _ ≤ ((ExponentialParameters.fullBottomCount d angle κ Y : ℝ) * (step : ℝ) /
        (ExponentialParameters.ell Y : ℝ)) * (1 - E) - cost * step :=
      sub_le_sub_left hmask _
    _ ≤ _ := hnorm'

#print axioms actualMeanPivotCount_lower_of_paperParameters

end LambertDigits.Resonance.Geometry.Converse.ExponentialData
