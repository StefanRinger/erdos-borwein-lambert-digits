import LambertDigits.PrimeInputs.Foundations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Size calculations for the middle principal-character block -/

noncomputable section

namespace LambertDigits.PrimeInputs

@[simp] theorem log_mean_lower_bound (X : ℝ) :
    Real.log (meanLowerBound X) = (Real.log X) ^ (1 / 2 : ℝ) :=
  Real.log_exp _

theorem log_mean_lower_bound_sq {X : ℝ} (hX : 1 < X) :
    (Real.log (meanLowerBound X)) ^ (2 : ℕ) = Real.log X := by
  rw [log_mean_lower_bound, ← Real.rpow_mul_natCast (Real.log_pos hX).le]
  norm_num

theorem mean_denominator_lower {X t : ℝ} (hX : 1 < X)
    (ht : (Real.log X) ^ (-1 / 2 : ℝ) ≤ |t|) :
    1 ≤ |t| * Real.log (meanLowerBound X) := by
  have heq : (Real.log X) ^ (-1 / 2 : ℝ) *
      (Real.log X) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (Real.log_pos hX)]
    norm_num
  rw [log_mean_lower_bound]
  calc
    1 = (Real.log X) ^ (-1 / 2 : ℝ) * (Real.log X) ^ (1 / 2 : ℝ) := heq.symm
    _ ≤ |t| * (Real.log X) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right ht
      (Real.rpow_pos_of_pos (Real.log_pos hX) (1 / 2 : ℝ)).le

theorem mean_height_ne_zero {X t : ℝ} (hX : 1 < X)
    (ht : (Real.log X) ^ (-1 / 2 : ℝ) ≤ |t|) : t ≠ 0 := by
  have hpos := (Real.rpow_pos_of_pos (Real.log_pos hX) (-1 / 2 : ℝ)).trans_le ht
  exact abs_pos.mp hpos

theorem modulus_bound_le_log_mean {X : ℝ} (hlog : 1 ≤ Real.log X) :
    modulusBound X ≤ Real.log (meanLowerBound X) := by
  rw [modulusBound, log_mean_lower_bound]
  exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)

theorem mean_error_le {X t C : ℝ} (hX : 1 < X)
    (hl : 1 ≤ LambertDigits.Collision.lambda X) (hC : 0 ≤ C)
    (ht : |t| < 10 * LambertDigits.Collision.lambda X) :
    C * (|t| + 4) / (Real.log (meanLowerBound X)) ^ (2 : ℕ) ≤ 14 * C := by
  have hlamlog : LambertDigits.Collision.lambda X ≤ Real.log X :=
    Real.log_le_self (Real.log_pos hX).le
  rw [log_mean_lower_bound_sq hX]
  apply (div_le_iff₀ (Real.log_pos hX)).mpr
  have hnum : |t| + 4 ≤ 14 * Real.log X := by linarith
  have hm := mul_le_mul_of_nonneg_left hnum hC
  nlinarith

#print axioms mean_error_le

end LambertDigits.PrimeInputs
