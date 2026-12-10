import LambertDigits.Averages.Basic.Harmonic

/-!
# Vanishing logarithmic density deficits

This analytic step separates the multiplication-table estimate from the
quantified octave entropy inequality. The nonnegative density and its
log-log weighted decay are the only inputs.
-/

open Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- A nonnegative sequence vanishes if its product with log-log vanishes. -/
theorem tendsto_nonneg_of_mul_loglog {ρ : ℕ → ℝ} (hρ : ∀ D, 0 ≤ ρ D)
    (hdecay : Tendsto (fun D : ℕ => ρ D * log (log D)) atTop (𝓝 0)) :
    Tendsto ρ atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall hρ) _ hdecay
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop 1]
    with D hD
  change 1 ≤ log (log (D : ℝ)) at hD
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (hρ D)

/-- The full octave deficit vanishes for every fixed word length and coefficient. -/
theorem tendsto_loglog_density_deficit {ρ : ℕ → ℝ} (hρ : ∀ D, 0 ≤ ρ D)
    (hdecay : Tendsto (fun D : ℕ => ρ D * log (log D)) atTop (𝓝 0))
    (C : ℝ) (r : ℕ) :
    Tendsto (fun D : ℕ =>
      C * (ρ D * (1 + log (log D)) + (1 + r) / log D)) atTop (𝓝 0) := by
  have hrho := tendsto_nonneg_of_mul_loglog hρ hdecay
  have hinv := tendsto_log_natCast_atTop.inv_tendsto_atTop.const_mul (1 + (r : ℝ))
  have hsum := (hrho.add hdecay).add hinv
  have hscaled := hsum.const_mul C
  simpa [mul_add, div_eq_mul_inv] using hscaled

end LambertDigits.Averages
