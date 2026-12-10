import LambertDigits.PrimeInputs.LargeHeightContourBounds
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRates
import LambertDigits.PrimeInputs.LargeHeightMellinTail

/-!
# Specializing the finite contour budgets to the paper parameters

The two definitions are exactly the two terms of the generic contour
majorant after a=-δ/8, b=1/logX, T=4λ, M=30000logX.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- Left-hand term of the finite rectangle majorant. -/
def contourLeftBudget (C X : ℝ) : ℝ :=
  2 * (4 * LambertDigits.Collision.lambda X) *
    ((C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) /
      (-(-(largeHeightWidth X / 8)))) *
      (2 * (blockLowerBound X) ^ (-(largeHeightWidth X / 8))) * (30000 * Real.log X))

/-- Sum of the two horizontal terms of the rectangle majorant. -/
def contourHorizontalBudget (C X : ℝ) : ℝ :=
  2 * (1 / Real.log X - (-(largeHeightWidth X / 8))) *
    (C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
      Real.exp (-Real.pi * (4 * LambertDigits.Collision.lambda X) / 2) *
      ((blockLowerBound X) ^ (1 / Real.log X) + X ^ (1 / Real.log X)) *
      (30000 * Real.log X))

/-- The left prefactor costs at most the fixed fifth power of the logarithm. -/
theorem contour_left_budget_le {C X : ℝ} (hC : 0 < C) (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) :
    contourLeftBudget C X ≤
      (96000000000 * C) * (Real.log X) ^ (5 : ℕ) *
        Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)) := by
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hL1 : 1 ≤ Real.log X := by linarith
  have hδ := large_height_width_pos hX1 hl0
  have hinv := inv_large_height_width_le hX1 hl0
  have hp : (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) ≤ 25 * (Real.log X) ^ (2 : ℕ) := by
    have hh : 0 ≤ 1 + 4 * LambertDigits.Collision.lambda X := by linarith
    have hh' : 1 + 4 * LambertDigits.Collision.lambda X ≤ 5 * Real.log X := by linarith
    nlinarith
  have hY : 0 < blockLowerBound X := Real.exp_pos _
  have hyexp : (blockLowerBound X) ^ (-(largeHeightWidth X / 8)) =
      Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)) := by
    rw [Real.rpow_def_of_pos hY]
    congr 1
    ring
  have heq : contourLeftBudget C X =
      3840000 * C * LambertDigits.Collision.lambda X *
        (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
        (1 / largeHeightWidth X) * Real.log X *
        Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)) := by
    rw [contourLeftBudget, hyexp]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ 3840000 * C * Real.log X *
        (25 * (Real.log X) ^ (2 : ℕ)) *
        (1000 * Real.log X) * Real.log X *
        Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)) := by
      gcongr
    _ = _ := by ring

/-- Both horizontal boundaries have the form treated in the rates module. -/
theorem contour_horizontal_budget_le {C X : ℝ} (hC : 0 < C) (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) :
    contourHorizontalBudget C X ≤
      (240000 * Real.exp 1 * C) * Real.log X *
        (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
        Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X) := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hL1 : 1 ≤ Real.log X := by linarith
  have hδ := large_height_width_pos hX1 hl0
  have hδhalf := large_height_width_le_half hX1 (by linarith)
  have hb : 1 / Real.log X ≤ 1 := (div_le_one hL).mpr hL1
  have hlen : 1 / Real.log X - (-(largeHeightWidth X / 8)) ≤ 2 := by linarith
  have hY : 0 < blockLowerBound X := Real.exp_pos _
  have hYX : blockLowerBound X ≤ X := exp_log_rpow_le_self hX0 hL1 (by norm_num)
  have hp0 := rpow_inv_log_le_exp_one hX1 hY hYX
  have hp1 := rpow_inv_log_le_exp_one hX1 hX0 le_rfl
  have hsum : (blockLowerBound X) ^ (1 / Real.log X) + X ^ (1 / Real.log X) ≤
      2 * Real.exp 1 := by linarith
  have he : -Real.pi * (4 * LambertDigits.Collision.lambda X) / 2 =
      -2 * Real.pi * LambertDigits.Collision.lambda X := by ring
  rw [contourHorizontalBudget, he]
  calc
    _ ≤ 2 * 2 * (C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
        Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X) *
        (2 * Real.exp 1) * (30000 * Real.log X)) := by
      gcongr
    _ = _ := by ring

/-- One uniform small finite contour budget holds beyond a single X
threshold; no character or twist parameter occurs in it. -/
theorem eventually_contour_budget_sum_le_one (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, contourLeftBudget C X + contourHorizontalBudget C X ≤ 1 := by
  have hl := korobovLeft_rate_tendsto_zero 5 (96000000000 * C)
  have hh := horizontal_rate_tendsto_zero (240000 * Real.exp 1 * C)
  have hlim := hl.add hh
  have hevent : ∀ᶠ X : ℝ in atTop,
      (96000000000 * C) * (Real.log X) ^ (5 : ℕ) *
        Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)) +
      (240000 * Real.exp 1 * C) * Real.log X *
        (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
        Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X) ≤ 1 := by
    have h := hlim.eventually_lt_const (by norm_num : (0 : ℝ) + 0 < 1)
    filter_upwards [h] with X hX
    simpa only [Real.rpow_ofNat] using hX.le
  filter_upwards [eventually_large_height_basis, hevent] with X hbase hrate
  exact (add_le_add (contour_left_budget_le hC hbase.1 hbase.2.1)
    (contour_horizontal_budget_le hC hbase.1 hbase.2.1)).trans hrate

#print axioms contour_left_budget_le
#print axioms contour_horizontal_budget_le
#print axioms eventually_contour_budget_sum_le_one

end LambertDigits.PrimeInputs
