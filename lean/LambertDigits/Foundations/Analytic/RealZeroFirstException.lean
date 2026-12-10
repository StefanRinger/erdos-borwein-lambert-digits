import LambertDigits.Foundations.Analytic.RealDyadicFloorBoundary
import LambertDigits.Foundations.Analytic.RealZeroWindow

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:exc, the true first exception tends to zero with the unchanged real small scales.
-/
theorem realZeroFirstExceptionFloorTendsto {c r t : ℕ} (d : MStarDataDiv (c ^ r))
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε : ℝ) (L : ℕ) :
    Tendsto (fun N : ℝ => dyadicFrequency
      ((realPaperWindow d c r t ε d.tailExponent L N).x1 d t) ⌊N⌋₊)
      atTop (𝓝 0) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hδ : (0 : ℝ) < (((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4 := by
    have hc0 : 0 < c := by omega
    positivity
  have hh := (zeroFirstException_tendsto_zero d hB (fun _ _ => rfl) hδ).comp
    (tendsto_nat_floor_atTop : Tendsto (fun N : ℝ => ⌊N⌋₊) atTop atTop)
  change Tendsto (fun N : ℝ => dyadicFrequency
    (firstException (realZeroSmallCutoff d.P₀ N)
      (realZeroSiteCount d.P₀ (c ^ t) d.tailExponent N) (c ^ t) d.coeff
      ((((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4)) ⌊N⌋₊) atTop (𝓝 0)
  simpa only [Function.comp_def, ZeroWindow.x1, ZeroWindow.threshold,
    realPaperWindow, zeroSmallCutoff, zeroSiteCount, realZeroSmallCutoff,
    realZeroSiteCount, activeMassFloorEq] using hh

/-- Paper: zero:exc, the actual site count lies below the counting endpoint without altering the real window.
-/
theorem realZeroSitesBelowFloor (P : Set ℕ) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, realZeroSiteCount P B η N ≤ ⌊N⌋₊ := by
  have hh := (tendsto_nat_floor_atTop : Tendsto (fun N : ℝ => ⌊N⌋₊) atTop atTop).eventually
    (eventually_zeroSiteCount_le_index P hB hη)
  simpa only [zeroSiteCount, realZeroSiteCount, activeMassFloorEq] using hh

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroFirstExceptionFloorTendsto
#print axioms LambertDigits.Foundations.Analytic.realZeroSitesBelowFloor
