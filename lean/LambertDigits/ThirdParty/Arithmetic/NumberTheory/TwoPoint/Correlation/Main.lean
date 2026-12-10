/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Top
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TopPrefix

/-! # The fully active correlation bound
-/

namespace LambertDigits.Correlation.Construction

/-- The correlation reduction, with Proposition P as its only
additional analytic input. -/
theorem fullyActiveCorrelationBound_of_propP (hprim : LambertDigits.Correlation.Interface.PrimeDistanceInput) (hP : PropP) :
    LambertDigits.Correlation.Interface.FullyActiveCorrelationBound :=
  fullyActiveCorrelationBound_of_activePrefix (activePrefixBound_of_propP hprim hP)

/-- The correlation theorem with PropP as its sole analytic input. -/
theorem fullyActiveCorrelationBound_of_components :
    LambertDigits.Correlation.Interface.PrimeDistanceInput → PropP → LambertDigits.Correlation.Interface.FullyActiveCorrelationBound :=
  fullyActiveCorrelationBound_of_propP

end LambertDigits.Correlation.Construction
