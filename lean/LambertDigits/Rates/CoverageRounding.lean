import LambertDigits.Rates.CoverageFinite
import LambertDigits.Normality.Divergence.Exponential.BlockScales

/-!
# Explicit rounding loss in the genuine selected-card count

Both the discarded end cells and the unused last
bottom block are charged at their literal finite sizes.
-/

noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical
namespace LambertDigits.Rates

/-- The actual two rounded counts retain their exact boundary loss. -/
theorem fullBottomFraction_bounds {angle μ : ℝ} {ell H step : ℕ}
    (ha : 0 ≤ angle) (hμ : 0 ≤ μ) (hell : 0 < ell) (hH : 0 < H)
    (hstep : 0 < step) :
    angle - (2 * μ + 5 * H) / ell - angle * (step : ℝ) / H ≤
        ((paperCellNumbers angle μ ell H).card : ℝ) * ((H / step : ℕ) : ℝ) * step / ell ∧
      ((paperCellNumbers angle μ ell H).card : ℝ) * ((H / step : ℕ) : ℝ) * step / ell ≤ angle := by
  have hL : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let x : ℝ := ((paperCellNumbers angle μ ell H).card : ℝ) * H / ell
  let y : ℝ := ((H / step : ℕ) : ℝ) * step / H
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hb := LambertDigits.Normality.Divergence.Exponential.paperCellNumbers_length_bounds ha hμ hH (L := ell)
  have hxhi : x ≤ angle := by
    apply (div_le_iff₀ hL).mpr
    exact hb.2
  have hxlo : angle - (2 * μ + 5 * H) / ell ≤ x := by
    apply (le_div_iff₀ hL).mpr
    have he : (angle - (2 * μ + 5 * H) / ell) * ell = angle * ell - 2 * μ - 5 * H := by
      field_simp
      ring
    rw [he]
    exact hb.1
  have hy := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.floor_block_fraction_bounds hH hstep
  change 1 - (step : ℝ) / H ≤ y ∧ y ≤ 1 at hy
  have he : x * y = ((paperCellNumbers angle μ ell H).card : ℝ) *
      ((H / step : ℕ) : ℝ) * step / ell := by
    dsimp only [x, y]
    field_simp
  rw [← he]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hy.1 hx0
    have hb' := mul_le_mul_of_nonneg_right hxhi (div_nonneg (Nat.cast_nonneg step) hHr.le)
    rw [mul_div_assoc]
    nlinarith
  · exact (mul_le_mul_of_nonneg_left hy.2 hx0).trans (by simpa only [mul_one] using hxhi)

variable {a : ℕ} {d : LambertDigits.Normality.Divergence.MStarDataDiv a} (C : ModelData d)

def coverageNumericalLoss (Y : ℕ) (angle : ℝ) (L0 k : ℕ) (pout : ℝ) : ℝ :=
  (2 * C.mean Y + 5 * (poissonCellHeight (C.mean Y) : ℝ)) / C.L Y +
    angle * (k + L0 : ℕ) / (poissonCellHeight (C.mean Y) : ℝ) +
      angle * coverageModelLoss angle (roughDensity (C.D Y)) (poissonCellHeight (C.mean Y)) L0 +
        coverageMaskLoss angle (roughDensity (C.D Y)) pout (k + L0)

/-- All losses are additive; no positivity assumption on `1-modelLoss`
is required in the finite argument. -/
theorem coverageCountLower_ge_explicit (Y : ℕ) {angle : ℝ} (L0 k : ℕ) (pout : ℝ)
    (ha : 0 ≤ angle) (hμ : 0 ≤ C.mean Y) (hell : 0 < C.L Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hstep : 0 < k + L0) :
    angle - coverageNumericalLoss C Y angle L0 k pout ≤
      coverageCountLower C Y angle L0 k pout := by
  have hf := fullBottomFraction_bounds ha hμ hell hH hstep
  change angle - (2 * C.mean Y + 5 * (poissonCellHeight (C.mean Y) : ℝ)) / C.L Y -
      angle * (k + L0 : ℕ) / (poissonCellHeight (C.mean Y) : ℝ) ≤
      coverageBottomFraction C Y angle L0 k ∧
    coverageBottomFraction C Y angle L0 k ≤ angle at hf
  have he : 0 ≤ coverageModelLoss angle (roughDensity (C.D Y))
      (poissonCellHeight (C.mean Y)) L0 := by
    unfold coverageModelLoss
    have hr : 0 < roughDensity (C.D Y) := by
      rw [← RoughnessVariance.primeDensity_primesLE]
      exact RoughnessVariance.primeDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2)
    have hc := centralPoissonConstant_pos
    positivity
  have hm := mul_le_mul_of_nonneg_right hf.2 he
  unfold coverageCountLower coverageNumericalLoss
  nlinarith [hf.1]

end LambertDigits.Rates

#print axioms LambertDigits.Rates.fullBottomFraction_bounds
#print axioms LambertDigits.Rates.coverageCountLower_ge_explicit
