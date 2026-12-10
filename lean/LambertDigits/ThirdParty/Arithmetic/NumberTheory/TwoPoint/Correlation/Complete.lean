/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Main
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PropPProof

/-! # Complete correlation construction
-/

namespace LambertDigits.Correlation.Construction

theorem fullyActiveCorrelationBound : LambertDigits.Correlation.Interface.PrimeDistanceInput → LambertDigits.Correlation.Interface.FullyActiveCorrelationBound :=
  fun hprim => fullyActiveCorrelationBound_of_propP hprim propP

end LambertDigits.Correlation.Construction
