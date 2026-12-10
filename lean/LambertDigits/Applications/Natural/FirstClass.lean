import LambertDigits.Resonance.Natural.PhaseDiagram
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-!
# All-active coefficient adapters for the application corollaries

The only analytic parameter is the proved AS correlation theorem. The assembly
module supplies it without hypotheses. Every ordinary M witness is all-active;
no coefficient sign or exceptional factor is discarded.
-/

noncomputable section
namespace LambertDigits.Applications.Natural
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary

/-- Paper: cor:EB (Corollary 9.1), ordinary local factors are all active. -/
theorem ordinaryIsAllActive {a : ℕ} {g : ℕ → ℤ} (hg : IsM a g) :
    IsMAllActive a g := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨d.toStar, ?_, ?_⟩
  · intro p hp hnot
    exact hp
  · intro n hn
    simpa only [MData.toStar_coeff] using hd n hn

/-- Paper: cor:res-phase-diagram (Corollary 3.13), the equivalent independent-base form.
-/
theorem allActiveNormalIffIndependent (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsMAllActive a g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B := by
  obtain ⟨c, t, hc, ht, hprimitive, ha, hdiagram⟩ :=
    LambertDigits.Resonance.Natural.allActivePhaseDiagram_exists_from_AS hAS hg
  rw [ha]
  exact (hdiagram B hB).trans
    (independent_power_iff_not_power hc ht hB hprimitive).symm

/-- Paper: cor:EB (Corollary 9.1), the ordinary coefficient-class adapter. -/
theorem ordinaryNormalIffIndependent (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsM a g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B :=
  allActiveNormalIffIndependent hAS hB (ordinaryIsAllActive hg)

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.ordinaryIsAllActive
#print axioms LambertDigits.Applications.Natural.allActiveNormalIffIndependent
#print axioms LambertDigits.Applications.Natural.ordinaryNormalIffIndependent
