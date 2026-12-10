import LambertDigits.Distribution.FullyActive
import LambertDigits.Pairs.Arithmetic.EPS

/-! # Closed EPS asymptotics and the independent upper criterion
-/
noncomputable section
open Filter LambertDigits.Pairs.Logarithmic
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: cor:eps-almost-all (Corollary 4.6), the full literal
statement for sources with any positive partner and unordered distinct
source pairs. Source: LambertDigits.Pairs.Arithmetic.epsAlmostAll. All additive-shift hypotheses are discharged.
-/
theorem epsAlmostAll :
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (Real.exp (-1)-ε)*x≤(N1 x : ℝ)) ∧
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (1/2-ε)*x≤(N2 x : ℝ)) ∧
    (∃C : ℝ,0<C ∧ ∀x : ℝ,1≤x → (N2 x : ℝ)≤C*x) ∧
    asymptoticsOn atTop ∧
    (upperPairBound → asymptoticsOn atTop) :=
  LambertDigits.Pairs.Arithmetic.epsAlmostAll theoremAS_fullyActive

/-- Paper: cor:eps-almost-all (Corollary 4.6), the upper cumulative
criterion alone implies every stated natural asymptotic. Source:
LambertDigits.Pairs.Arithmetic.epsAsymptoticsOfUpperCriterion; the logarithmic Corollary equivalence with densities is not imported. This proof
uses neither the additive-shift estimate nor a pair upper-order input.
-/
theorem epsFromCumulativeUpper (hupper : upperPairBound) :
    asymptoticsOn atTop :=
  LambertDigits.Pairs.Arithmetic.epsAsymptoticsOfUpperCriterion hupper

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.epsAlmostAll
#print axioms LambertDigits.Distribution.epsFromCumulativeUpper
