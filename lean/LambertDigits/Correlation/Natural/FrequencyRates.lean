import LambertDigits.Correlation.Natural.NatCorrelation

/-!
# Explicit rates for the finite interpolation remainder

Order 32 and frequency step λ^(-9/8) give a remainder of order λ^(-4).
After multiplication by λ², both this remainder and the AS saving
vanish on the half-λ scales.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- The exact power calculation for the chosen fixed interpolation order. -/
theorem phase_rest_power {L : ℝ} (hL : 0 < L) :
    (L ^ (-9 / 8 : ℝ)) ^ (32 : ℕ) * L ^ (32 : ℕ) = L ^ (-4 : ℝ) := by
  rw [← Real.rpow_natCast (L ^ (-9 / 8 : ℝ)) 32,
    ← Real.rpow_mul hL.le, ← Real.rpow_natCast L 32, ← Real.rpow_add hL]
  norm_num

/-- The full remainder factor, including the circle Lipschitz constant
and an arbitrary moment constant D. -/
theorem phase_rest_rate {L : ℝ} (hL : 0 < L) (D : ℝ) :
    (2 * Real.pi * L ^ (-9 / 8 : ℝ)) ^ (32 : ℕ) * (D * L ^ (32 : ℕ)) =
      ((2 * Real.pi) ^ (32 : ℕ) * D) * L ^ (-4 : ℝ) := by
  calc
    _ = ((2 * Real.pi) ^ (32 : ℕ) * D) *
        ((L ^ (-9 / 8 : ℝ)) ^ (32 : ℕ) * L ^ (32 : ℕ)) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [phase_rest_power hL]

/-- The remainder is below any fixed prescribed λ^(-2) bound. -/
theorem tendsto_lambda_sq_mul_phase_rest (D : ℝ) :
    Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
      (D * (LambertDigits.Collision.lambda Z) ^ (-4 : ℝ))) atTop (𝓝 0) := by
  have hp : Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (-2 : ℝ))
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp LambertDigits.PrimeInputs.lambda_tendsto
  have hh : Tendsto (fun Z : ℝ => D * (LambertDigits.Collision.lambda Z) ^ (-2 : ℝ))
      atTop (𝓝 0) := by simpa only [mul_zero] using hp.const_mul D
  apply hh.congr'
  filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0] with Z hL
  have he : (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
      (LambertDigits.Collision.lambda Z) ^ (-4 : ℝ) = (LambertDigits.Collision.lambda Z) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (LambertDigits.Collision.lambda Z) 2, ← Real.rpow_add hL]
    norm_num
  rw [← he]
  ring

/-- After reducing the λ parameter by the fixed factor two, the AS
saving remains stronger than λ^(-2). -/
theorem tendsto_lambda_sq_mul_exp_neg_sqrt_half {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
      Real.exp (-(a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))))
      atTop (𝓝 0) := by
  have ha' : 0 < a * Real.sqrt (1 / 2 : ℝ) := mul_pos ha (by positivity)
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc] using
    tendsto_lambda_sq_mul_exp_neg_sqrt ha'

#print axioms phase_rest_power
#print axioms phase_rest_rate
#print axioms tendsto_lambda_sq_mul_phase_rest
#print axioms tendsto_lambda_sq_mul_exp_neg_sqrt_half

end LambertDigits.Correlation.Natural
