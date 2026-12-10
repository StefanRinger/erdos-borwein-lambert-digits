import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ActualPrimeTails
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The explicit Rankin exponent from the raw tilted prime sum

The prime-sum hypothesis is stated before the Rankin subtraction.  The
cutoff subtraction is derived from `z ≤ N^(1/u)` and `cut=N^(A/u)`.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem rankin_cutoff_log_lower {N z u A : ℝ}
    (hN : 1 < N) (hz : 1 < z) (hu : 0 < u) (hA : 1 ≤ A)
    (hzN : z ≤ N ^ (1 / u)) :
    A * Real.log A ≤ (Real.log A / Real.log z) * Real.log (N ^ (A / u)) := by
  have hlogN := Real.log_pos hN
  have hlogz := Real.log_pos hz
  have hlogA := Real.log_nonneg hA
  have hzlog : Real.log z ≤ Real.log N / u := by
    have hh := Real.log_le_log (by linarith : 0 < z) hzN
    rw [Real.log_rpow (by linarith : 0 < N)] at hh
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hh
  have hzmul : u * Real.log z ≤ Real.log N := by
    simpa only [mul_comm] using (le_div_iff₀ hu).mp hzlog
  rw [Real.log_rpow (by linarith : 0 < N)]
  rw [show Real.log A / Real.log z * (A / u * Real.log N) =
    A * Real.log A * Real.log N / (u * Real.log z) by ring]
  apply (le_div_iff₀ (mul_pos hu hlogz)).mpr
  have hm := mul_le_mul_of_nonneg_left hzmul (mul_nonneg (by linarith : 0 ≤ A) hlogA)
  nlinarith

theorem primeRankinExponent_le_of_tilted_sum (T z : ℕ) {N u A v : ℝ}
    (hN : 1 < N) (hz : 1 < (z : ℝ)) (hu : 0 < u) (hA : 1 ≤ A)
    (hzN : (z : ℝ) ≤ N ^ (1 / u))
    (hprime : (∑ p ∈ middleWindow T z,
      ((p : ℝ) ^ (Real.log A / Real.log z - 1) - (p : ℝ)⁻¹)) ≤ A * v) :
    primeRankinExponent T z (Real.log A / Real.log z) (N ^ (A / u)) ≤
      -A * (Real.log A - v) := by
  have hc := rankin_cutoff_log_lower hN hz hu hA hzN
  unfold primeRankinExponent
  linarith

end LambertDigits.Digits.Foundation.Resonant
