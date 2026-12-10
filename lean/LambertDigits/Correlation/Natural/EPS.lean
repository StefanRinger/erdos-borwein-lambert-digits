import LambertDigits.Correlation.Natural.EPSNaturalDensities
import LambertDigits.Correlation.Natural.EPSPairs

/-! # Cumulative EPS asymptotics from the local plus-collision limit

Source and cross-boundary counts come from `LambertDigits.Pairs.Logarithmic`. A linear majorant
for the cumulative pair count is derived here directly from its local
increment. No additional EPS-III import is therefore needed. The pair
limit is explicitly not derived from weak Poisson convergence.
Existing natural hitting and singleton adapters then give source and
multiplicity densities.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- The paper source convention: N₁ counts sources with a partner,
not represented heights. -/
theorem n1_tendsto_from_cplus
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N1 x : ℝ) / x) atTop
      (𝓝 (1 - Real.exp (-1))) :=
  LambertDigits.Correlation.Natural.EPSDensities.N1_tendsto_of_N2_tendsto (n2_tendsto_from_cplus hC)

/-- Every fixed multiplicity has its natural Poisson frequency. -/
theorem multiplicities_tendsto_from_cplus
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) (k : ℕ) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.Sk k x : ℝ) / x) atTop
      (𝓝 (Real.exp (-1) / (k.factorial : ℝ))) :=
  LambertDigits.Correlation.Natural.EPSDensities.Sk_tendsto_of_N2_tendsto (n2_tendsto_from_cplus hC) k

/-- The qualitative form of `cor:eps-almost-all` with the filter of all
real scales, from a single local collision limit. -/
theorem eps_asymptotics_from_cplus
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) :
    LambertDigits.Pairs.Logarithmic.asymptoticsOn atTop :=
  LambertDigits.Correlation.Natural.EPSDensities.natural_asymptotics_of_n2_tendsto (n2_tendsto_from_cplus hC)

#print axioms n1_tendsto_from_cplus
#print axioms multiplicities_tendsto_from_cplus
#print axioms eps_asymptotics_from_cplus

end LambertDigits.Correlation.Natural
