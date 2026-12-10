import LambertDigits.Profiles.Adaptive.PositiveCentralZone
import LambertDigits.Profiles.Adaptive.PositiveMultiplicativeComparison

/-! # The actual translated Poisson window lies in the full central band -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the upper edge required
for the locally absorbed comparisons, uniform in every allowed remainder.
-/
theorem centralZoneUpperEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) →
        ((z+b : ℕ) : ℝ) ≤ 5*(profileIndex Y : ℝ)/4+1 := by
  have hratio := Window.logOverRootTendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/100))
  filter_upwards [centralZoneCoveredEventually hK hs,chiLeHalfNu hK hs,
    lambda_tendsto.eventually_ge_atTop 2,nu_tendsto.eventually_ge_atTop 1,
    hratio,profileIndexTendsto.eventually_ge_atTop 40]
      with Y hzone hχ hlam hnu hratio hV
  intro z hz b hb
  have hdist := (hzone z hz b hb).2.1
  have huν : radius s Y ≤ nu Y := by
    apply (sqrt_le_sqrt (show chi s Y ≤ nu Y by linarith)).trans
    exact sqrt_le_self_iff.mpr (Or.inr hnu)
  have hroot : 0 < sqrt (lambda Y) := sqrt_pos.mpr (by linarith)
  have hνroot : 100*nu Y ≤ sqrt (lambda Y) := by
    have h := (div_le_iff₀ hroot).mp hratio
    linarith
  have hfloor : lambda Y ≤ (profileIndex Y : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hrootScale := sqrtFloorScaleBound (show 1 ≤ profileIndex Y by omega) hfloor
  have hνV : 50*nu Y ≤ sqrt (profileIndex Y : ℝ) := by linarith
  have hproduct := mul_le_mul_of_nonneg_right hνV (sqrt_nonneg (profileIndex Y : ℝ))
  have hcoef := mul_le_mul_of_nonneg_right
    (show 4*(radius s Y+1) ≤ 8*nu Y by linarith)
    (sqrt_nonneg (profileIndex Y : ℝ))
  have hright := (abs_le.mp hdist).2
  have hsq := sq_sqrt (Nat.cast_nonneg (profileIndex Y))
  have hV0 : (0 : ℝ) ≤ profileIndex Y := Nat.cast_nonneg _
  nlinarith

/-- Paper: prop:positive (Proposition F.32), the actual central
Poisson window has the paper's multiplicative slope comparison.
-/
theorem centralSlopeBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) →
        initialSlope s Y/(2*Γ^2)^(comparisonSteps (12/c) s Y) ≤ s (z+b) ∧
        s (z+b) ≤ (2*Γ^2)^(comparisonSteps (12/c) s Y)*initialSlope s Y := by
  filter_upwards [centralZoneCoveredEventually hK hs,centralZoneUpperEventually hK hs,
    profileIndexTendsto.eventually (hK.centeredMultiplicativeSlopeBoundsEventually hs)]
      with Y hzone hupper hslope
  intro z hz b hb
  have hg := hzone z hz b hb
  exact hslope (z+b) (comparisonSteps (12/c) s Y) hg.1
    (hupper z hz b hb) hg.2.2.1 hg.2.2.2

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralZoneUpperEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralSlopeBoundsEventually
