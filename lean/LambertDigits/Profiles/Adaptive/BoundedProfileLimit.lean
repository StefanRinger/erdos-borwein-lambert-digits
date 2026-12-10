import LambertDigits.Profiles.Adaptive.CenteredProfileSequence
import LambertDigits.Profiles.Adaptive.ExponentialProfileExtension

/-! # The complete monotone limit-profile step on an actual bounded-spread subsequence -/

noncomputable section
open Filter Set Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 1.
After the paper's monotone reflection, the actual centered profiles have
an integer, monotone, right-continuous limit with the same exponential
envelope and exact stabilization on its constant continuity intervals.
The selected integer centers still diverge and retain bounded spread.
-/
theorem ProfileClass.limitProfileAlongBoundedSpread
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Ici N))
    (hs : BoundedSpread s) :
    ∃ (v : ℕ → ℕ) (C₀ C₁ : ℝ), Tendsto v atTop atTop ∧ 0 ≤ C₀ ∧ 0 < C₁ ∧
      (∀ i, s (v i) * Real.sqrt (v i : ℝ) ≤ C₀) ∧
      ∃ g : ℝ → ℤ, ExponentialLimitProfile g C₁ (windowGrowthBase c Γ) ∧
        StabilizesOnConstantIntervals (fun i => centeredProfile ψ (v i)) id g := by
  obtain ⟨v, C, hv, hspread⟩ := hs
  have hspread' (i : ℕ) : s (v i) * Real.sqrt (v i : ℝ) ≤ max C 0 :=
    (hspread i).trans (le_max_left C 0)
  obtain ⟨C₁, hC₁, hseq⟩ := hK.centeredProfileSequence hm v hv (max C 0)
    (le_max_right C 0) hspread'
  obtain ⟨σ, hσ, g, hg, hstab⟩ := extractExponentialLimitProfile hseq
    (zero_lt_one.trans hK.windowGrowthBaseGtOne)
  refine ⟨fun i => v (σ i), max C 0, C₁, hv.comp hσ.tendsto_atTop,
    le_max_right C 0, hC₁, fun i => hspread' (σ i), g, hg, ?_⟩
  intro a b hab ha hb heq
  exact hstab a b hab ha hb heq

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.limitProfileAlongBoundedSpread
