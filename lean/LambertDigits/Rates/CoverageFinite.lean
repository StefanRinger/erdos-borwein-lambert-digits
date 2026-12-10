import LambertDigits.Rates.CoverageErrors
import LambertDigits.Normality.Divergence.Exponential.OverallMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowAssembly

/-!
# Finite global coverage at arbitrary actual scales

Sum the genuine cell expectations and retain every
explicit model, membership, and rounding loss. No fixed dilation schedule
is imposed on the arithmetic source.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Rates

variable {a : ℕ} {d : LambertDigits.Normality.Divergence.MStarDataDiv a} (C : ModelData d)

def coverageBottomFraction (Y : ℕ) (angle : ℝ) (L0 k : ℕ) : ℝ :=
  ((C.actualCellNumbers Y angle).card : ℝ) *
    ((poissonCellHeight (C.mean Y) / (k + L0) : ℕ) : ℝ) * (k + L0 : ℕ) / C.L Y

def coverageCountLower (Y : ℕ) (angle : ℝ) (L0 k : ℕ) (pout : ℝ) : ℝ :=
  coverageBottomFraction C Y angle L0 k *
    (1 - coverageModelLoss angle (roughDensity (C.D Y)) (poissonCellHeight (C.mean Y)) L0) -
      coverageMaskLoss angle (roughDensity (C.D Y)) pout (k + L0)

/-- Exact finite global coverage, with only numerical hypotheses left
after the genuine cell expectations have been established. -/
theorem actualMeanPivotCount_lower_from_cells (Y : ℕ) {angle : ℝ} (vbar : ℤ)
    (L0 k : ℕ) {pout : ℝ} (ha : 0 < angle) (hv0 : 0 ≤ vbar)
    (hvμ : (vbar : ℝ) < C.mean Y) (hH : 0 < poissonCellHeight (C.mean Y))
    (hD : 0 < C.D Y) (hL : 0 < C.L Y) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hp : 0 ≤ pout)
    (hK : ∀ c : ↥(C.actualCellNumbers Y angle),
      (poissonCellHeight (C.mean Y) : ℝ) / (2 * angle) ≤
        cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c)
    (hcover : ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y angle),
      let H := poissonCellHeight (C.mean Y)
      let K := cellWindowLength angle (C.mean Y) vbar H c
      let I : ℝ := ((H / (k + L0) : ℕ) : ℝ)
      let m : ℝ := (K : ℝ) * roughDensity (C.D Y)
      let τ := coverageReserve angle (roughDensity (C.D Y)) H
      I * (1 - 7 / m - exp (-(m / 2 * L0 * centralPoissonConstant / H)) -
        8 / (m * centralPoissonConstant)) - (1 + I / τ) * m * pout ≤
      C.actualCellMean Y angle vbar L0 k τ (r, c)) :
    coverageCountLower C Y angle L0 k pout ≤
      C.actualMeanPivotCount Y angle vbar L0 k
        (coverageReserve angle (roughDensity (C.D Y)) (poissonCellHeight (C.mean Y))) *
          (k + L0 : ℕ) / ((Fintype.card (C.Dilation Y) : ℝ) * C.L Y) := by
  let H := poissonCellHeight (C.mean Y)
  let step := k + L0
  let rho := roughDensity (C.D Y)
  let τ := coverageReserve angle rho H
  let I : ℝ := ((H / step : ℕ) : ℝ)
  let E := coverageModelLoss angle rho H L0
  let base : ℝ := I * (1 - E)
  let cost : ℝ := (1 + I / τ) * rho * pout
  let K : ↥(C.actualCellNumbers Y angle) → ℕ :=
    fun c => cellWindowLength angle (C.mean Y) vbar H c
  let rowCount : ℝ := Fintype.card (C.Dilation Y)
  let cellCount : ℝ := Fintype.card ↥(C.actualCellNumbers Y angle)
  have hrho : 0 < rho := by
    rw [show rho = roughDensity (C.D Y) from rfl, ← RoughnessVariance.primeDensity_primesLE]
    exact RoughnessVariance.primeDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have hτ : 0 < τ := coverageReserve_pos ha hrho hH
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hLr : (0 : ℝ) < C.L Y := Nat.cast_pos.mpr hL
  have hrowCount : 0 < rowCount := by
    apply Nat.cast_pos.mpr
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨C.D Y, mem_Ioc.mpr ⟨Nat.div_lt_self hD (by norm_num), le_rfl⟩⟩⟩
  have hμ : 0 ≤ C.mean Y := by
    have hv : (0 : ℝ) ≤ vbar := by exact_mod_cast hv0
    linarith
  have hsumK : ∑ c : ↥(C.actualCellNumbers Y angle), K c ≤ C.L Y := by
    calc
      _ = ∑ c ∈ C.actualCellNumbers Y angle, cellWindowLength angle (C.mean Y) vbar H c :=
        sum_coe_sort _ _
      _ ≤ _ := sum_cellWindowLength_le ha hμ hv0 hvμ hH
  have hsumKr : (∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ)) ≤ (C.L Y : ℝ) := by
    exact_mod_cast hsumK
  have hpoint (r : C.Dilation Y) (c : ↥(C.actualCellNumbers Y angle)) :
      base - cost * (K c : ℝ) ≤ C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hc := hcover r c
    change I * (1 - 7 / ((K c : ℝ) * rho) -
      exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / H)) -
        8 / (((K c : ℝ) * rho) * centralPoissonConstant)) -
      (1 + I / τ) * ((K c : ℝ) * rho) * pout ≤ _ at hc
    have he := cell_model_loss_le ha hrho hH (hK c) (L0 := L0)
    have he' : 1 - E ≤ 1 - 7 / ((K c : ℝ) * rho) -
        exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / H)) -
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) := by
      change 7 / ((K c : ℝ) * rho) +
        exp (-(((K c : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / H)) +
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) ≤ E at he
      linarith
    have hm := mul_le_mul_of_nonneg_left he' hI
    calc
      _ = I * (1 - E) - (1 + I / τ) * ((K c : ℝ) * rho) * pout := by
        dsimp only [base, cost]; ring
      _ ≤ _ := sub_le_sub_right hm _
      _ ≤ _ := hc
  have hrow (r : C.Dilation Y) :
      cellCount * base - cost * (C.L Y : ℝ) ≤
        ∑ c : ↥(C.actualCellNumbers Y angle), C.actualCellMean Y angle vbar L0 k τ (r, c) := by
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset ↥(C.actualCellNumbers Y angle))) => hpoint r c)
    have he : (∑ c : ↥(C.actualCellNumbers Y angle), (base - cost * (K c : ℝ))) =
        cellCount * base - cost * ∑ c : ↥(C.actualCellNumbers Y angle), (K c : ℝ) := by
      rw [sum_sub_distrib, sum_const, ← mul_sum]
      simp only [card_univ, nsmul_eq_mul, cellCount]
    rw [he] at hs
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsumKr hcost) _).trans hs
  have htotal : rowCount * (cellCount * base - cost * (C.L Y : ℝ)) ≤
      C.actualMeanPivotCount Y angle vbar L0 k τ := by
    rw [C.actualMeanPivotCount_eq_sum_cells Y angle vbar L0 k τ hQ hN]
    calc
      _ = ∑ _r : C.Dilation Y, (cellCount * base - cost * (C.L Y : ℝ)) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, rowCount]
      _ ≤ _ := sum_le_sum (fun r _ => hrow r)
  have hnorm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htotal (Nat.cast_nonneg step))
    (mul_nonneg hrowCount.le hLr.le)
  have hnorm' : coverageBottomFraction C Y angle L0 k * (1 - E) - cost * step ≤
      C.actualMeanPivotCount Y angle vbar L0 k τ * step / (rowCount * C.L Y) := by
    calc
      _ = (rowCount * (cellCount * base - cost * (C.L Y : ℝ))) *
          (step : ℝ) / (rowCount * (C.L Y : ℝ)) := by
        unfold coverageBottomFraction
        dsimp only [base, cellCount, I, H, step]
        rw [Fintype.card_coe]
        field_simp [hrowCount.ne', hLr.ne']
        <;> ring
      _ ≤ _ := hnorm
  have hmask : cost * step ≤ coverageMaskLoss angle rho pout step :=
    coverage_mask_cost_le ha hrho hH hp
  exact (sub_le_sub_left hmask _).trans hnorm'

#print axioms actualMeanPivotCount_lower_from_cells

end LambertDigits.Rates
