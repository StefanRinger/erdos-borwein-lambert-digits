import LambertDigits.Pisot.Transfer.AdditiveFrameworkAssembly
import LambertDigits.Pisot.Transfer.AdditiveReconstruction
import LambertDigits.Pisot.Transfer.ActiveExpectedGain
import LambertDigits.Pisot.Transfer.PisotFrameworkParameter
import LambertDigits.Pisot.Transfer.ActiveAtomCap

/-! # Closing the actual additive frame -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem additive_framework_gain {β : ℝ} (hβ : IsPisot β) {f : ℕ → ℤ}
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    let F := additiveFramework hβ f C hC c hbound J hJ
    ∀ᶠ Y : ℝ in atTop,
      (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
        (F.scale Y).middleGain := by
  filter_upwards [eventually_active_gain_mean_rate hβ.1 hC hc hbound hdiv]
    with Y hY
  simpa only [additiveFramework, additiveFrameworkScale, sub_sub_cancel,
    FrameworkScale.M, FrameworkScale.middleGain, activeGainMean] using
      hY (activeWNat f C c Y)

/-- The complete strongly additive cube frame, at the actual active-prime
scales, with every field proved. Neither Bertrand--Mathis nor a torus
maximum-entropy theorem is used in this arithmetic construction. -/
theorem additive_hasCubeFrame {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ)
    (hbound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) :
    HasCubeFrame (companionMatrix (minpoly ℤ β)) β
      (powerPoint β (betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f))) := by
  obtain ⟨C₀,hbound₀⟩ := hbound
  let C : ℝ := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hb : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C :=
    fun p hp => (hbound₀ p hp).trans (le_max_right _ _)
  obtain ⟨J,hJ,hgrid⟩ := exists_admissibleGrid (companionMatrix (minpoly ℤ β))
  obtain ⟨B,ρ,c,hB,hρ0,hρ1,hc,hcβ,hcρ,hdecay⟩ := exists_pisot_cut_parameters hβ
  refine ⟨J,hJ,hgrid,additiveFramework hβ f C hC c hb J hJ,rfl,rfl,rfl,?_⟩
  exact additive_framework_assembly hβ hC hc hb hdiv J hJ
    (additive_framework_reconstruct hβ hC hc hb hdiv hB hρ0 hρ1 hcβ hcρ hdecay J hJ)
    (additive_framework_atom_bound hβ hC hc hb hdiv J hJ hgrid)
    (additive_framework_gain hβ hC hc hb hdiv J hJ)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.additive_framework_gain
#print axioms LambertDigits.Pisot.Transfer.additive_hasCubeFrame
