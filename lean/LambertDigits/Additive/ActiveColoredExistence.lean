import LambertDigits.Additive.ActiveColoredKernel
import LambertDigits.Additive.ActiveCoupling

/-! # The genuine full family of active colour couplings exists -/

noncomputable section
open Filter LambertDigits.Additive.Model
open scoped Classical Topology

namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active phase field has a simultaneous family of genuine full
colour couplings on every sufficiently large real scale. -/
theorem coloredFieldCouplingsEventually (w : ℕ → ℕ) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, Nonempty (ColoredFieldCouplings w C Csmall g hC Y) := by
  filter_upwards [coloredCouplingEventually hdiv (Nat.cast_nonneg Csmall) hg C hC]
    with Y hY
  exact ⟨fun a => Classical.choice (hY a)⟩

end LambertDigits.Additive.Active
