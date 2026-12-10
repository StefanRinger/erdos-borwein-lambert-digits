import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Complete
import LambertDigits.Distribution.PrimeDistanceInput

/-! The fully active correlation theorem, independent of the later numerical endpoint certificates. -/

namespace LambertDigits.Distribution

/-- Paper: thm:AS (Theorem E.1), fully active case. -/
theorem theoremAS_fullyActive : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound :=
  LambertDigits.Correlation.Construction.fullyActiveCorrelationBound LambertDigits.Correlation.Natural.prime_distance_input

#check @theoremAS_fullyActive
#print axioms theoremAS_fullyActive

end LambertDigits.Distribution
