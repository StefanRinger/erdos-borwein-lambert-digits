import LambertDigits.Correlation.Natural.HStar
import LambertDigits.Correlation.Scale.MainTheorem

/-! The required Theorem connection through the fully established H* adapter.
-/

namespace LambertDigits.Correlation.Natural

/-- The complete Theorem under Theorem AS alone, with exactly the
existing LambertDigits.Correlation.Scale assembly and no new analytic obligations.
-/
theorem theorem_a_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : LambertDigits.Correlation.Scale.theoremAStatement :=
  LambertDigits.Correlation.Scale.theorem_a_from_h_star (h_star_from_theorem_as hAS)

#check @theorem_a_from_theorem_as
#print axioms theorem_a_from_theorem_as

end LambertDigits.Correlation.Natural
