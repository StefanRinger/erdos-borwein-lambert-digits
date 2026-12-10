
import LambertDigits.Pisot.Twist.KernelFrameworkAssembly
import LambertDigits.Pisot.Twist.KernelReconstruction
import LambertDigits.Pisot.Twist.KernelAtomCap
import LambertDigits.Pisot.Transfer.ActiveExpectedGain
import LambertDigits.Pisot.Transfer.PisotFrameworkParameter
import LambertDigits.Pisot.Transfer.TorusEntropyConclusion

/-!
# Completion of the actual twist framework

The sources, scales, and color values are those of the original f.
The new periodic remainder record is inserted into the expected gain
already established for arbitrary records. The cube framework itself
needs no standard-theory theorem. Only the final passage to Haar
genericity uses standard torus maximal entropy.
-/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

/-- Paper: thm:addpisot-twist (Theorem 7.5), the actual twist-frame gain. -/
theorem twist_framework_gain {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀) {f : ℕ → ℤ}
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    let F := twistFramework hβ χ k₀ hk f C hC c hbound J hJ
    ∀ᶠ Y : ℝ in atTop,
      (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
        (F.scale Y).middleGain := by
  filter_upwards [eventually_active_gain_mean_rate hβ.1 hC hc hbound hdiv]
    with Y hY
  simpa only [twistFramework, twistFrameworkScale, sub_sub_cancel,
    FrameworkScale.M, FrameworkScale.middleGain, activeGainMean] using
      hY (twistWNat k₀ hk f C c Y)

/-- Paper: thm:addpisot-twist (Theorem 7.5). The literal twisted series has a complete cube frame, for every Pisot
base including the integer case. Every arithmetic frame field is proved. -/
theorem twist_hasCubeFrame {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ z : ℤ, Int.gcd z (k₀ : ℤ) = 1 → χ z ≠ 0)
    (f : ℕ → ℤ)
    (hbound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) :
    HasCubeFrame (companionMatrix (minpoly ℤ β)) β
      (powerPoint β (betaSeries β (fun n => χ (n : ℤ) *
        LambertDigits.Averages.stronglyAdditiveCompanion f n))) := by
  obtain ⟨C₀, hbound₀⟩ := hbound
  let C : ℝ := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hb : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C :=
    fun p hp => (hbound₀ p hp).trans (le_max_right _ _)
  obtain ⟨J, hJ, hgrid⟩ := exists_admissibleGrid (companionMatrix (minpoly ℤ β))
  obtain ⟨B, ρ, c, hB, hρ0, hρ1, hc, hcβ, hcρ, hdecay⟩ :=
    exists_pisot_cut_parameters hβ
  refine ⟨J, hJ, hgrid, twistFramework hβ χ k₀ hk f C hC c hb J hJ, rfl, rfl, rfl, ?_⟩
  exact twist_framework_assembly hβ χ k₀ hk hC hc hb hdiv J hJ
    (twist_framework_reconstruct hβ hk hχ hC hc hb hdiv hB hρ0 hρ1 hcβ hcρ hdecay J hJ)
    (twist_framework_atom_bound hβ hk hχ hunit hC hc hb hdiv J hJ hgrid)
    (twist_framework_gain hβ χ k₀ hk hC hc hb hdiv J hJ)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twist_framework_gain
#print axioms LambertDigits.Pisot.Twist.twist_hasCubeFrame
