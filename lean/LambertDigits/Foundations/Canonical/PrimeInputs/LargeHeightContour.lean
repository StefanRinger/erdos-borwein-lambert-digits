import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightContourGeometry
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightContourParameter
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLogLBound

/-!
# Uniform finite Mellin-contour bound from Khale

The only quantified data outside the X threshold are the absolute gamma
constant and the absolute rates. The logarithm branch is chosen only
after X, q, χ and t are fixed. The theorem supplies the missing finite
input for the large prime-block height.
-/

noncomputable section
open Complex Set Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- The entire finite part of the right-hand Mellin line is uniformly
bounded. The L-function growth bound, logarithm-branch construction, Borel
application, pole cancellation, Cauchy shift and all finite boundary errors
are discharged in this statement. Khale is the only literature input. -/
theorem eventually_finite_mellin_bound (hKhale : khaleZeroFree) :
    ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ‖∫ v : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
            mellinBlockIntegrand χ t (1 / Real.log X) (blockLowerBound X) X v‖ ≤ 2 := by
  obtain ⟨C, hC, hKontur⟩ := exists_contour_integral_majorant
  filter_upwards [eventually_large_height_basis, eventually_contour_budget_sum_le_one C hC]
    with X hbase hbudget
  rcases hbase with ⟨hX, hl, hQ3, hL1⟩
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hδ := large_height_width_pos hX1 hl0
  have hδhalf := large_height_width_le_half hX1 (by linarith)
  have haLo : -(1 / 8 : ℝ) ≤ -(largeHeightWidth X / 8) := by linarith
  have ha : -(largeHeightWidth X / 8) < 0 := by linarith
  have hb : 0 < 1 / Real.log X := by positivity
  have hbHi : 1 / Real.log X ≤ 1 := (div_le_one hL).mpr hL1
  have hT : 1 ≤ 4 * LambertDigits.Collision.lambda X := by linarith
  have hM : 0 ≤ 30000 * Real.log X := by positivity
  have hY₀ : 1 ≤ blockLowerBound X := by
    rw [blockLowerBound, Real.one_le_exp_iff]
    exact Real.rpow_nonneg hL.le _
  have hY₀pos : 0 < blockLowerBound X := Real.exp_pos _
  have hY : blockLowerBound X ≤ X :=
    exp_log_rpow_le_self hX0 hL1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  intro q hq hqQ χ t htlo hthi
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨F, hF, _hExp, hRight, hFbound⟩ :=
    exists_logL_region_with_bound_of_Khale hKhale hX hl hQ3 hq hqQ χ htlo hthi
  have hG := shifted_log_differentiable_on hX1 hl0 hF
  have hGbound : ∀ z ∈ largeHeightContour X,
      ‖shiftedLog F t z‖ ≤ 30000 * Real.log X := by
    intro z hz
    have hshift := large_height_contour_shift_bounds (t := t) hX1 hl0 hz
    exact hFbound _ hshift.1 hshift.2
  have hfinite := hKontur (-(largeHeightWidth X / 8)) (1 / Real.log X)
    (4 * LambertDigits.Collision.lambda X) (30000 * Real.log X) (blockLowerBound X) X
    (shiftedLog F t) haLo ha hb hbHi hT hM hY₀ hY hG hGbound
  change ‖∫ v : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
      contourKernel (shiftedLog F t) (blockLowerBound X) X
        (((1 / Real.log X : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
    contourLeftBudget C X + contourHorizontalBudget C X at hfinite
  rw [contour_integral_right_eq_mellin_block_integral hX1 hl0 hY₀pos hX0 χ hRight] at hfinite
  exact hfinite.trans (hbudget.trans (by norm_num))

#print axioms eventually_finite_mellin_bound

end LambertDigits.PrimeInputs
