import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A direct convex-secant bound for the prime tilt

For 1≤p≤z and A≥1, convexity of exp gives
`p^(log A / log z)-1 ≤ (A-1) log p / log z`.
This avoids an integral or a prime-power moment expansion for the A budget.
-/

namespace LambertDigits.Digits.Foundation.Resonant

theorem rpow_log_secant {A z p : ℝ} (hA : 1 ≤ A) (hz : 1 < z)
    (hp : 1 ≤ p) (hpz : p ≤ z) :
    p ^ (Real.log A / Real.log z) - 1 ≤ (A - 1) * Real.log p / Real.log z := by
  have hA0 : 0 < A := by linarith
  have hp0 : 0 < p := by linarith
  have hlogz := Real.log_pos hz
  let t := Real.log p / Real.log z
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg hp) hlogz.le
  have ht1 : t ≤ 1 := (div_le_one hlogz).mpr (Real.log_le_log hp0 hpz)
  have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log A))
    (show 0 ≤ 1 - t by linarith) ht0 (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hA0] at hh
  rw [Real.rpow_def_of_pos hp0]
  have he : Real.log p * (Real.log A / Real.log z) = t * Real.log A := by dsimp [t]; ring
  rw [he]
  rw [mul_div_assoc]
  change Real.exp (t * Real.log A) - 1 ≤ (A - 1) * t
  nlinarith

theorem rpow_tilt_term_le_secant {A z p : ℝ} (hA : 1 ≤ A) (hz : 1 < z)
    (hp : 1 ≤ p) (hpz : p ≤ z) :
    p ^ (Real.log A / Real.log z - 1) - p⁻¹ ≤
      ((A - 1) / Real.log z) * (Real.log p / p) := by
  have hp0 : 0 < p := by linarith
  have hh := div_le_div_of_nonneg_right (rpow_log_secant hA hz hp hpz) hp0.le
  rw [Real.rpow_sub hp0, Real.rpow_one]
  calc
    p ^ (Real.log A / Real.log z) / p - p⁻¹ =
      (p ^ (Real.log A / Real.log z) - 1) / p := by ring
    _ ≤ ((A - 1) * Real.log p / Real.log z) / p := hh
    _ = _ := by ring

end LambertDigits.Digits.Foundation.Resonant
