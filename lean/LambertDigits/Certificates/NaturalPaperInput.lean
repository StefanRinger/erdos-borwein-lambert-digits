import LambertDigits.Certificates.NaturalPaperAggregation
import LambertDigits.Certificates.NaturalWindow

/-! The conditional pure input with the paper's exact fixed encoding, r=1. -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding

/-- Fixed-encoding form of Proposition, for r=1. The sole collision
hypothesis is the literal full dilation mean of the unit-aggregated positive excess.
-/
theorem finiteProxyHittingAllScales_rOne_of_paper {c t : ℕ} [NeZero c]
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : PureEncodedExcessAllScales tags 1 t) :
    FiniteProxyHittingAllScales (r := 1) d sites k := by
  have ht0 : 0 < t := by omega
  exact finiteProxyHittingAllScales_rOne_of_aggregated d sites k ht0 h26 hprime
    (aggregatedExcessMean_tendsto_of_paper_rOne d sites k tags hc ht0 hex)

/-- The fixed tag family in the paper supplies every finite encoding in the r=1 case. -/
theorem all_finite_windows_rOne_of_paper {c t : ℕ} [NeZero c]
    (d : GeneralLocalData (c ^ t))
    (tags : ∀ P k : ℕ, PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hex : PaperAllScaleExcess (r := 1) d tags) :
    ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingAllScales (r := 1) d P.primesLE k := by
  intro P k hP hk hS
  exact finiteProxyHittingAllScales_rOne_of_paper d P.primesLE k (tags P k)
    hc ht h26 (fun p hp => Nat.prime_of_mem_primesLE hp) (hex P k hP hk hS)

#print axioms finiteProxyHittingAllScales_rOne_of_paper
#print axioms all_finite_windows_rOne_of_paper

end LambertDigits.Certificates
