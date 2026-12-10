import LambertDigits.Pairs.Logarithmic.LowerBound
import LambertDigits.Correlation.Natural.EPSNaturalDensities
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The cumulative upper criterion for all natural EPS asymptotics -/
noncomputable section
open Filter LambertDigits.Pairs.Logarithmic
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:eps-almost-all (Corollary 4.6), the actual extended-real
cumulative upper bound is equivalent to the true all-scale pair limit.
No correlation theorem and no EPS upper-order bound is used. -/
theorem epsUpperCriterionIff :
    upperPairBound ↔
      Tendsto (fun x : ℝ => (N2 x : ℝ)/x) atTop (𝓝 (1/2)) := by
  constructor
  · intro hOben
    apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨x0,hx0,hbound⟩ := pairs_lower_half ((1/2-r)/2) (by linarith)
      filter_upwards [eventually_ge_atTop x0] with x hx
      have hxpos : 0<x := by linarith
      have hl := (le_div_iff₀ hxpos).mpr (hbound x hx)
      linarith
    · intro r hr
      have hrE : ((1/2 : ℝ) : EReal)<(r : EReal) := EReal.coe_lt_coe_iff.mpr hr
      have he := eventually_lt_of_limsup_lt (hOben.trans_lt hrE)
      exact he.mono (fun x hx => EReal.coe_lt_coe_iff.mp hx)
  · intro h
    exact (EReal.tendsto_coe.mpr h).limsup_eq.le

/-- Paper: cor:eps-almost-all (Corollary 4.6), the cumulative upper
bound alone gives all three stated natural asymptotics on every real
scale, consuming the existing natural LambertDigits.Correlation.Natural transfer unchanged.
-/
theorem epsAsymptoticsOfUpperCriterion (hupper : upperPairBound) :
    asymptoticsOn atTop :=
  LambertDigits.Correlation.Natural.EPSDensities.natural_asymptotics_of_n2_tendsto
    (epsUpperCriterionIff.mp hupper)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.epsUpperCriterionIff
#print axioms LambertDigits.Pairs.Arithmetic.epsAsymptoticsOfUpperCriterion
