import LambertDigits.Profiles.Adaptive.BoundedProfileLimit
import LambertDigits.Profiles.Adaptive.GaussianProduct
import LambertDigits.Profiles.Adaptive.ShiftedScales

/-! # Prepared genuine centers and a common nonzero Gaussian shift -/
noncomputable section
open Filter Set Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Steps 1, 2 and 4.
Only data subsequently consumed by the actual final limit are stored.
-/
structure BoundedProfileData (ψ : ℕ → ℤ) (s : ℕ → ℝ) where
  centers : ℕ → ℕ
  centersTendsto : Tendsto centers atTop atTop
  centersPositive : ∀ i, 0 < centers i
  bound : ℝ
  boundNonneg : 0 ≤ bound
  spreadBound : ∀ i, s (centers i) * sqrt (centers i : ℝ) ≤ bound
  profile : ℝ → ℤ
  profileMonotone : Monotone profile
  stabilizes : StabilizesOnConstantIntervals (fun i => centeredProfile ψ (centers i)) id profile
  shift : ℝ
  scaleLarge : ∀ i, 2 ≤ shiftedScale (centers i) shift
  gaussianProducts : ∀ B : ℕ, 2 ≤ B →
    Multipliable (fun j : ℕ => gaussianFactor profile (gaussianBaseAngle B j) shift) ∧
      0 < ∏' j : ℕ, ‖gaussianFactor profile (gaussianBaseAngle B j) shift‖

/-- Paper: prop:bounded (Proposition F.33), Steps 1, 2 and 4.
The sequence, exact stabilization, and nonzero Gaussian shift are constructed
from bounded spread. No nonvanishing hypothesis remains in the input.
-/
theorem ProfileClass.preparedBoundedProfileData
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Ici N))
    (hs : BoundedSpread s) : Nonempty (BoundedProfileData ψ s) := by
  obtain ⟨v, C₀, C₁, hv, hC₀, hC₁, hspread, g, hg, hstab⟩ :=
    hK.limitProfileAlongBoundedSpread hm hs
  obtain ⟨t, ht⟩ := gaussianFactorsAllBasesProduct hg hC₁.le hK.windowGrowthBaseGtOne.le
  have hgood : ∀ᶠ i : ℕ in atTop, 2 ≤ shiftedScale (v i) t ∧ 0 < v i := by
    filter_upwards [(shiftedScaleTendsto hv t).eventually_ge_atTop 2,
      hv.eventually_ge_atTop 1] with i hi hvi
    exact ⟨hi, by omega⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hgood
  refine ⟨{
    centers := fun i => v (i + M)
    centersTendsto := hv.comp (tendsto_add_atTop_nat M)
    centersPositive := fun i => (hM (i + M) (by omega)).2
    bound := C₀
    boundNonneg := hC₀
    spreadBound := fun i => hspread (i + M)
    profile := g
    profileMonotone := hg.monotone
    stabilizes := ?_
    shift := t
    scaleLarge := fun i => (hM (i + M) (by omega)).1
    gaussianProducts := fun B hB => (ht B hB).2 }⟩
  intro a b hab ha hb heq
  exact (tendsto_add_atTop_nat M).eventually (hstab a b hab ha hb heq)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.preparedBoundedProfileData
