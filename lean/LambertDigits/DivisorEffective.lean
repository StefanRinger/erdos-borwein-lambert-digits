import LambertDigits.Rates.Effective.RealDivisorBound

/-! # The real-cutoff form of the explicit divisor-density estimate

`lem:divisor-effective`.
The density is identified with the actual positive-prefix divisor event.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits

/-- `lem:divisor-effective`: the actual real-cutoff divisor density.
-/
abbrev realDivisorDensity := LambertDigits.Rates.Effective.realDivisorDensity

/-- `lem:divisor-effective`: the finite proportion of positive
integers with a divisor in the literal real interval `(D/2,D]`.
-/
abbrev realDivisorPrefixProportion := LambertDigits.Rates.Effective.realDivisorPrefixProportion

/-- `lem:divisor-effective`: the actual
positive-prefix proportions converge to the explicitly defined density.
-/
theorem real_divisor_density_limit {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (realDivisorPrefixProportion D) atTop (𝓝 (realDivisorDensity D)) :=
  LambertDigits.Rates.Effective.realDivisorPrefixProportion_tendsto hD

/-- `lem:divisor-effective`:
for every real cutoff at least three, the density of integers having
a divisor in `(D/2,D]` is at most `10.2 * (log D)^(-delta_F)`.
-/
theorem effective_divisor_density_bound_real {D : ℝ} (hD : 3 ≤ D) :
    realDivisorDensity D ≤ (51 / 5 : ℝ) * (Real.log D) ^ (-LambertDigits.Rates.fordExponent) :=
  LambertDigits.Rates.Effective.realDivisorDensity_le_effective_erdos hD

#print axioms real_divisor_density_limit
#print axioms effective_divisor_density_bound_real

end LambertDigits
