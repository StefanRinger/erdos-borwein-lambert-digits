import LambertDigits.Correlation.Natural.EPSPairsFromAS
import LambertDigits.Correlation.Natural.EPS

/-! Qualitative EPS asymptotics for n+ω(n), assuming only Theorem AS. -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

theorem n1_tendsto_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N1 x : ℝ) / x) atTop
      (𝓝 (1 - Real.exp (-1))) :=
  n1_tendsto_from_cplus (plus_collision_from_theorem_as hAS)

theorem multiplicities_tendsto_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (k : ℕ) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.Sk k x : ℝ) / x) atTop
      (𝓝 (Real.exp (-1) / (k.factorial : ℝ))) :=
  multiplicities_tendsto_from_cplus (plus_collision_from_theorem_as hAS) k

theorem eps_asymptotics_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    LambertDigits.Pairs.Logarithmic.asymptoticsOn atTop :=
  eps_asymptotics_from_cplus (plus_collision_from_theorem_as hAS)

#check @n2_tendsto_from_theorem_as
#check @n1_tendsto_from_theorem_as
#check @eps_asymptotics_from_theorem_as
#print axioms n2_tendsto_from_theorem_as
#print axioms n1_tendsto_from_theorem_as
#print axioms multiplicities_tendsto_from_theorem_as
#print axioms eps_asymptotics_from_theorem_as

end LambertDigits.Correlation.Natural
