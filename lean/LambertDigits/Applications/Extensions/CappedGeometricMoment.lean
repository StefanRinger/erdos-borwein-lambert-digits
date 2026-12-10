import LambertDigits.Partial.CappedValuationMeans
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Comparison of finite valuation caps with a summable
monotone majorant. The actual mark is not assumed monotone. -/

noncomputable section
open Finset Filter LambertDigits.Partial
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), finite capped
geometric means preserve pointwise upper bounds. -/
theorem cappedGeometricMeanMono {x : ℝ} (hx : 0 ≤ x) (hxOne : x ≤ 1)
    {f g : ℕ → ℝ} (hfg : ∀ v, f v ≤ g v) (k : ℕ) :
    cappedGeometricMean x f k ≤ cappedGeometricMean x g k := by
  unfold cappedGeometricMean
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_right (hfg v) (pow_nonneg hx _))) (sub_nonneg.mpr hxOne))
    (mul_le_mul_of_nonneg_right (hfg k) (pow_nonneg hx _))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), caps of a monotone
majorant have monotone geometric means, including the full last atom. -/
theorem cappedGeometricMeansMonotone {x : ℝ} (hx : 0 ≤ x)
    {g : ℕ → ℝ} (hg : Monotone g) :
    Monotone (fun k => cappedGeometricMean x g k) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [← cappedGeometricMeanTelescoping, ← cappedGeometricMeanTelescoping,
    sum_range_succ]
  have : 0 ≤ (g (k + 1) - g k) * x ^ (k + 1) :=
    mul_nonneg (sub_nonneg.mpr (hg (Nat.le_succ k))) (pow_nonneg hx _)
  linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2), summability of the
majorant supplies the true cap limit and eliminates the final atom. -/
theorem cappedGeometricMeanTendsto {x : ℝ} {g : ℕ → ℝ}
    (hg : Summable (fun v => g v * x ^ v)) :
    Tendsto (fun k => cappedGeometricMean x g k) atTop
      (𝓝 ((1 - x) * ∑' v, g v * x ^ v)) := by
  have hsum := hg.hasSum.tendsto_sum_nat
  have hzero := hg.tendsto_atTop_zero
  simpa only [cappedGeometricMean, mul_zero, add_zero] using
    (hsum.const_mul (1 - x)).add hzero

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual capped
mark mean is bounded by the full summable expectation of a monotone
majorant; no monotonicity of the unit-mark function is asserted. -/
theorem cappedGeometricMeanLeFull {x : ℝ} (hx : 0 ≤ x) (hxOne : x ≤ 1)
    {f g : ℕ → ℝ} (hfg : ∀ v, f v ≤ g v) (hgMono : Monotone g)
    (hgSum : Summable (fun v => g v * x ^ v)) (k : ℕ) :
    cappedGeometricMean x f k ≤ (1 - x) * ∑' v, g v * x ^ v := by
  refine (cappedGeometricMeanMono hx hxOne hfg k).trans ?_
  apply ge_of_tendsto (cappedGeometricMeanTendsto hgSum)
  filter_upwards [eventually_ge_atTop k] with j hj
  exact cappedGeometricMeansMonotone hx hgMono hj

end LambertDigits.Applications.Extensions
