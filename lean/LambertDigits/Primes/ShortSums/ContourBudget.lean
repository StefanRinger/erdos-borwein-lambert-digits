import LambertDigits.Primes.ShortSums.ContourParameter
import LambertDigits.PrimeInputs.LargeHeightMellinTail

/-! # Real budgets of the separate, narrower contour -/

noncomputable section
open Filter LambertDigits.PrimeInputs
open scoped Topology

namespace LambertDigits.Primes.ShortSums

def leftBound (C X : ℝ) : ℝ :=
  (96000000000 * C) * (Real.log X) ^ (5 : ℕ) *
    Real.exp (-(width X / 8) * Real.log (blockLowerBound X))

def horizontalBound (C X : ℝ) : ℝ :=
  (240000 * Real.exp 1 * C) * Real.log X *
    (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
    Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X)

theorem eventually_budget_le_one (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, leftBound C X + horizontalBound C X ≤ 1 := by
  have hl := left_rate_tendsto_zero 5 (96000000000 * C)
  have hh := horizontal_rate_tendsto_zero (240000 * Real.exp 1 * C)
  have h := (hl.add hh).eventually_lt_const (show (0 : ℝ) + 0 < 1 by norm_num)
  filter_upwards [h] with X hX
  simpa only [leftBound, horizontalBound, Real.rpow_ofNat] using hX.le

/-- Comparing the unchanged generic contour majorant with the new rates. -/
theorem contour_majorant_le {C X : ℝ} (hC : 0 < C) (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) (hL1 : 1 ≤ Real.log X) :
    2 * (4 * LambertDigits.Collision.lambda X) *
        ((C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) / (-(-(width X / 8)))) *
          (2 * (blockLowerBound X) ^ (-(width X / 8))) * (30000 * Real.log X)) +
      2 * (1 / Real.log X - (-(width X / 8))) *
        (C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
          Real.exp (-Real.pi * (4 * LambertDigits.Collision.lambda X) / 2) *
          ((blockLowerBound X) ^ (1 / Real.log X) + X ^ (1 / Real.log X)) *
          (30000 * Real.log X)) ≤
      leftBound C X + horizontalBound C X := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL := Real.log_pos hX1
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hd := width_pos hX1
  have hdhalf := width_le_half hL1
  have hinv := inv_width_le hL1
  have hp : (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) ≤ 25 * (Real.log X) ^ (2 : ℕ) := by
    have hpos : 0 ≤ 1 + 4 * LambertDigits.Collision.lambda X := by linarith
    have hb : 1 + 4 * LambertDigits.Collision.lambda X ≤ 5 * Real.log X := by linarith
    nlinarith
  have hY : 0 < blockLowerBound X := Real.exp_pos _
  have hYX : blockLowerBound X ≤ X := exp_log_rpow_le_self hX0 hL1 (by norm_num)
  apply add_le_add
  · have hyexp : (blockLowerBound X) ^ (-(width X / 8)) =
        Real.exp (-(width X / 8) * Real.log (blockLowerBound X)) := by
      rw [Real.rpow_def_of_pos hY]
      congr 1
      ring
    rw [hyexp, leftBound]
    calc
      _ = 3840000 * C * LambertDigits.Collision.lambda X *
          (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
          (1 / width X) * Real.log X *
          Real.exp (-(width X / 8) * Real.log (blockLowerBound X)) := by
        field_simp
        ring
      _ ≤ 3840000 * C * Real.log X * (25 * (Real.log X) ^ (2 : ℕ)) *
          (1000 * Real.log X) * Real.log X *
          Real.exp (-(width X / 8) * Real.log (blockLowerBound X)) := by gcongr
      _ = _ := by ring
  · have hb : 1 / Real.log X ≤ 1 := (div_le_one hL).mpr hL1
    have hlen : 1 / Real.log X - (-(width X / 8)) ≤ 2 := by linarith
    have hsum : (blockLowerBound X) ^ (1 / Real.log X) + X ^ (1 / Real.log X) ≤
        2 * Real.exp 1 := by
      have hp0 := rpow_inv_log_le_exp_one hX1 hY hYX
      have hp1 := rpow_inv_log_le_exp_one hX1 hX0 le_rfl
      linarith
    have he : -Real.pi * (4 * LambertDigits.Collision.lambda X) / 2 =
        -2 * Real.pi * LambertDigits.Collision.lambda X := by ring
    rw [he, horizontalBound]
    calc
      _ ≤ 2 * 2 * (C * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
          Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X) *
          (2 * Real.exp 1) * (30000 * Real.log X)) := by gcongr
      _ = _ := by ring

#print axioms eventually_budget_le_one
#print axioms contour_majorant_le

end LambertDigits.Primes.ShortSums
