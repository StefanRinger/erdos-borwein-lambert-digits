import LambertDigits.Profiles.Adaptive.PositiveCentralGeometry
import LambertDigits.Profiles.Adaptive.PositiveFibers
import LambertDigits.Profiles.Adaptive.AdaptiveEffectiveSpread
import LambertDigits.Profiles.Adaptive.ConcentrationParameters

/-! # The actual growing central zone is covered by root-window steps -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), every actual central
Poisson count and every translate by b≤sqrt(mu) lies in the central
comparison range and is covered from floor(lambda) by O_c(u+1) genuine
integer root-window steps.
-/
theorem centralZoneCoveredEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) →
        3*(profileIndex Y : ℝ)/4-1 ≤ ((z+b : ℕ) : ℝ) ∧
        |((z+b : ℕ) : ℝ)-(profileIndex Y : ℝ)| ≤
          4*(radius s Y+1)*sqrt (profileIndex Y : ℝ) ∧
        z+b ≤ profileIndex Y+comparisonSteps (12/c) s Y*
          ⌈c*sqrt (profileIndex Y : ℝ)/3⌉₊ ∧
        profileIndex Y ≤ z+b+comparisonSteps (12/c) s Y*
          ⌈c*sqrt (profileIndex Y : ℝ)/3⌉₊ := by
  have hratio := Window.logOverRootTendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/100))
  filter_upwards [poissonMeanDeviation hK hs,poissonMeanLeLambda hK hs,
    chiLeHalfNu hK hs,lambda_tendsto.eventually_ge_atTop 2,
    nu_tendsto.eventually_ge_atTop 1,hratio,profileIndexTendsto.eventually_ge_atTop 40]
    with Y hdev hMeanLe hχ hlam hnu hratio hV
  intro z hz b hb
  have hlam0 : 0 < lambda Y := by linarith
  have hroot : 0 < sqrt (lambda Y) := sqrt_pos.mpr hlam0
  have hsquare : sqrt (lambda Y)^2 = lambda Y := sq_sqrt hlam0.le
  have hVlo : (profileIndex Y : ℝ) ≤ lambda Y := Nat.floor_le hlam0.le
  have hVhi : lambda Y ≤ (profileIndex Y : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hu0 : 0 ≤ radius s Y := sqrt_nonneg _
  have huν : radius s Y ≤ nu Y := by
    apply (sqrt_le_sqrt (show chi s Y ≤ nu Y by linarith)).trans
    exact sqrt_le_self_iff.mpr (Or.inr hnu)
  have hνroot : 100*nu Y ≤ sqrt (lambda Y) := by
    have h := (div_le_iff₀ hroot).mp hratio
    linarith
  have hsmall : 20*nu Y+1 ≤ sqrt (lambda Y) := by linarith
  have hz' := (LambertDigits.Foundations.Entropy.mem_poisson_central (poissonMean s Y) (radius s Y) z).mp hz
  have hdist := positiveCentralDistanceBudget hlam0.le (poissonMeanNonneg s Y) hu0
    hVlo hVhi hMeanLe hdev hz' hb hsmall
  have hmul := mul_le_mul_of_nonneg_right hνroot hroot.le
  have hcap : (radius s Y+2)*sqrt (lambda Y) ≤ 3*lambda Y/100 := by
    have hcoef := mul_le_mul_of_nonneg_right
      (show radius s Y+2 ≤ 3*nu Y by linarith) hroot.le
    nlinarith
  have hband : 3*(profileIndex Y : ℝ)/4-1 ≤ ((z+b : ℕ) : ℝ) := by
    have hδ := (abs_le.mp (hdist.trans hcap)).1
    linarith
  have hrootScale := sqrtFloorScaleBound (show 1 ≤ profileIndex Y by omega) hVhi
  have hscaled : |((z+b : ℕ) : ℝ)-(profileIndex Y : ℝ)| ≤
      4*(radius s Y+1)*sqrt (profileIndex Y : ℝ) := by
    calc
      _ ≤ (radius s Y+2)*sqrt (lambda Y) := hdist
      _ ≤ (radius s Y+2)*(2*sqrt (profileIndex Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hrootScale (by linarith)
      _ ≤ 4*(radius s Y+1)*sqrt (profileIndex Y : ℝ) := by
        nlinarith [mul_nonneg hu0 (sqrt_nonneg (profileIndex Y : ℝ))]
  have hcover := rootStepCoverOfDistance hK.widthPos
    (show 0 ≤ 4*(radius s Y+1) by positivity) (profileIndex Y) (z+b) hscaled
  have hr : ⌈3*(4*(radius s Y+1))/c⌉₊ = comparisonSteps (12/c) s Y := by
    unfold comparisonSteps
    congr 1
    ring
  exact ⟨hband,hscaled,by simpa only [hr] using hcover.1,
    by simpa only [hr] using hcover.2⟩

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralZoneCoveredEventually
