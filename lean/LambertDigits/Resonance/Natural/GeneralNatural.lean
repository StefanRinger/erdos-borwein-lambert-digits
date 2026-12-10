import LambertDigits.Resonance.Natural.FiniteWindows
import LambertDigits.Certificates.NaturalCorollary

noncomputable section
namespace LambertDigits.Resonance.Natural
open Filter Finset
open LambertDigits.Collision LambertDigits.Binary LambertDigits.Binary.FiniteEncoding
open scoped BigOperators Classical Topology

/-- Paper: thm:res-general (Theorem 3.11) and
cor:res-general-natural-conditional (Corollary 3.12),
the circle law and natural words on all scales.
-/
theorem generalNaturalConclusion_of_theoremAS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d := by
  apply LambertDigits.Certificates.generalNaturalConclusion_of_finite_windows d hc hr ht
  intro P k _hP _hk _hS
  exact finiteProxyHittingAllScales_of_theoremAS hAS d P.primesLE k
    (by omega) (by omega) (fun p hp => Nat.prime_of_mem_primesLE hp)

end LambertDigits.Resonance.Natural
