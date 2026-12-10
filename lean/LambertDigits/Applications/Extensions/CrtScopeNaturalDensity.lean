

import LambertDigits.Applications.Extensions.CrtScopeVoid
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:additive-shift-scope (Remark 4.3), the exact positive
natural density of the periodic subfamily of genuine void sites. -/
theorem crtScopeVoidNaturalDensity :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion crtScopeVoid) atTop (𝓝 (457 / 1225 : ℝ)) := by
  have h := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic crtScopeVoid
    (show 0 < 44100 by norm_num) crtScopeVoidPeriodic
  have heq : LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity crtScopeVoid 44100 =
      (457 / 1225 : ℝ) := by
    rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity, crtScopeVoidPeriodCard]
    norm_num
  rwa [heq] at h

/-- Paper: rem:additive-shift-scope (Remark 4.3), the natural lower
bound belongs to the actual multiplicity, at every sufficiently large prefix. -/
theorem crtScopeZeroNaturalLower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (457 / 1225 : ℝ) - ε ≤
        LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun m => LambertDigits.Additive.Model.H crtScopeShift m = 0) N := by
  classical
  have he := crtScopeVoidNaturalDensity.eventually (lt_mem_nhds (by linarith :
    (457 / 1225 : ℝ) - ε < 457 / 1225))
  filter_upwards [he] with N hN
  apply hN.le.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  simp only [mem_filter] at hm ⊢
  exact ⟨hm.1, crtScopeVoidHasZeroMultiplicity hm.2⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.crtScopeVoidNaturalDensity
#print axioms LambertDigits.Applications.Extensions.crtScopeZeroNaturalLower
