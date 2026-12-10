import LambertDigits.Correlation.Natural.PlusCollision
import LambertDigits.Correlation.Natural.EPSPairs

/-! The cumulative EPS pair asymptotic, with Theorem AS as its sole input. -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

theorem n2_tendsto_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N2 x : ℝ) / x) atTop (𝓝 (1 / 2)) :=
  n2_tendsto_from_cplus (plus_collision_from_theorem_as hAS)

#check @n2_tendsto_from_theorem_as
#print axioms n2_tendsto_from_theorem_as

end LambertDigits.Correlation.Natural
