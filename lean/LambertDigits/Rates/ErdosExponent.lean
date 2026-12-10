import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponent in the effective Erdős estimate

The rational estimates below use the convergent logarithm expansion, not
prime tables. They support the explicit divisor-density estimate.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Rates

/-- The Rankin parameter. -/
def erdosRankinParameter : ℝ := 1 / Real.log 2

/-- The Ford exponent appearing in the elementary effective Erdős bound. -/
def fordExponent : ℝ :=
  erdosRankinParameter * Real.log erdosRankinParameter - erdosRankinParameter + 1

/-- A table-free rational lower bound for the logarithm of two. -/
theorem erdos_log_two_lower : (693 / 1000 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- A table-free rational upper bound for the logarithm of two. -/
theorem erdos_log_two_upper : Real.log 2 < (694 / 1000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Convenient rational bounds for the Rankin parameter. -/
theorem erdosRankinParameter_bounds :
    (36 / 25 : ℝ) < erdosRankinParameter ∧ erdosRankinParameter < 29 / 20 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [erdosRankinParameter, lt_div_iff₀ hpos]
    nlinarith [erdos_log_two_upper]
  · rw [erdosRankinParameter, div_lt_iff₀ hpos]
    nlinarith [erdos_log_two_lower]

/-- The logarithm of the Rankin parameter is controlled by rational bounds. -/
theorem erdosRankinParameter_log_bounds :
    (9 / 25 : ℝ) < Real.log erdosRankinParameter ∧
      Real.log erdosRankinParameter < 93 / 250 := by
  have hlo := Real.sum_range_le_log_div (x := (11 / 61 : ℝ))
    (by norm_num) (by norm_num) 1
  have hhi := Real.log_div_le_sum_range_add (x := (9 / 49 : ℝ))
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hmono0 := Real.log_le_log (by norm_num : (0 : ℝ) < 36 / 25)
    erdosRankinParameter_bounds.1.le
  have hmono1 := Real.log_le_log
    (by linarith [erdosRankinParameter_bounds.1] : 0 < erdosRankinParameter)
    erdosRankinParameter_bounds.2.le
  constructor <;> linarith

/-- The effective exponent is positive and less than one tenth. -/
theorem fordExponent_bounds : 0 < fordExponent ∧ fordExponent < 1 / 10 := by
  rcases erdosRankinParameter_bounds with ⟨hz0, hz1⟩
  rcases erdosRankinParameter_log_bounds with ⟨hl0, hl1⟩
  unfold fordExponent
  constructor <;> nlinarith

theorem fordExponent_pos : 0 < fordExponent := fordExponent_bounds.1

theorem fordExponent_lt_one_tenth : fordExponent < 1 / 10 := fordExponent_bounds.2

/-- The parameter formula agrees exactly with the displayed exponent. -/
theorem fordExponent_eq_probe :
    fordExponent = 1 - (1 + Real.log (Real.log 2)) / Real.log 2 := by
  simp only [fordExponent, erdosRankinParameter, one_div, Real.log_inv]
  ring

end LambertDigits.Rates
