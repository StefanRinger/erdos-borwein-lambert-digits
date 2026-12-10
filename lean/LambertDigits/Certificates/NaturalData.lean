import LambertDigits.Binary.ProxyWindowData

/-! The exact finite marked hitting input on all real scales. -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary

/-- The finite-window input retains the original source phases and every
subcell, and uses all scales rather than an existential good-scale set. -/
def FiniteProxyHittingAllScales {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) : Prop :=
  ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ J : Finset ℤ,
    ∀ θ : J → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ,
      Tendsto (finiteProxyWindowMean d sites k ψ J θ) atTop
        (𝓝 (finiteProxyWindowLimit d sites k ψ J θ))

end LambertDigits.Certificates
