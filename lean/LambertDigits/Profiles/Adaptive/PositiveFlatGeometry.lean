import LambertDigits.Profiles.Adaptive.PositiveFlatRates

/-! # The literal flat good-event window and its root-window cover -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), cubic logarithmic remainders
are negligible on the square-root scale.
-/
theorem cubicLogOverRootTendsto :
    Tendsto (fun Y => nu Y^3/sqrt (lambda Y)) atTop (𝓝 0) := by
  simpa only [sqrt_eq_rpow] using logPowerOverLambdaPowerTendsto 3
    (by norm_num : (0 : ℝ) < 1/2)

/-- Paper: prop:positive (Proposition F.32), the actual flat radius is
at most nu, while retaining its sharper square-root logarithmic definition.
-/
theorem flatRadiusLeNu {Y : ℝ} (hnu : 1 ≤ nu Y) : flatRadius Y ≤ nu Y := by
  have hpos : 0 < nu Y := by linarith
  have hlog : log (nu Y) ≤ nu Y := (log_le_sub_one_of_pos hpos).trans (by linarith)
  exact (sqrt_le_sqrt hlog).trans (sqrt_le_self_iff.mpr (Or.inr hnu))

/-- Paper: prop:positive (Proposition F.32), the whole interval
[mu-t₀-1,mu+t₀+d₀+1] is in the full central band and is covered from
floor(lambda) by O_c(1+sqrt(log nu)) actual integer root steps.
-/
theorem flatZoneCoveredEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ z : ℕ,
      poissonMean s Y-flatCountRadius Y-1 ≤ (z : ℝ) →
      (z : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 →
        3*(profileIndex Y : ℝ)/4-1 ≤ (z : ℝ) ∧
        (z : ℝ) ≤ 5*(profileIndex Y : ℝ)/4+1 ∧
        z ≤ profileIndex Y+flatSteps c Y*⌈c*sqrt (profileIndex Y : ℝ)/3⌉₊ ∧
        profileIndex Y ≤ z+flatSteps c Y*⌈c*sqrt (profileIndex Y : ℝ)/3⌉₊ := by
  have hratio := cubicLogOverRootTendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/100))
  filter_upwards [poissonMeanDeviation hK hs,lambda_tendsto.eventually_ge_atTop 2,
    nu_tendsto.eventually_ge_atTop 1,hratio,profileIndexTendsto.eventually_ge_atTop 40]
      with Y hdev hlam hnu hratio hV
  intro z hlo hhi
  have hlam0 : 0 < lambda Y := by linarith
  have hroot : 0 < sqrt (lambda Y) := sqrt_pos.mpr hlam0
  have hnu0 : 0 ≤ nu Y := by linarith
  have hp2 : 1 ≤ nu Y^2 := one_le_pow₀ hnu
  have hnuPow : nu Y ≤ nu Y^3 := by
    have h := mul_le_mul_of_nonneg_left hp2 hnu0
    nlinarith
  have hp3 : 1 ≤ nu Y^3 := one_le_pow₀ hnu
  have hrest := (flatRestBoundBounds hnu).2
  have hνroot : 100*nu Y^3 ≤ sqrt (lambda Y) := by
    have h := (div_le_iff₀ hroot).mp hratio
    linarith
  have hsmall : (flatRestBound Y : ℝ)+20*nu Y+2 ≤ sqrt (lambda Y) := by linarith
  have hVlo : (profileIndex Y : ℝ) ≤ lambda Y := Nat.floor_le hlam0.le
  have hVhi : lambda Y ≤ (profileIndex Y : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hdist : |(z : ℝ)-(profileIndex Y : ℝ)| ≤
      flatCountRadius Y+(flatRestBound Y : ℝ)+20*nu Y+2 := by
    have hd := abs_le.mp hdev
    have hR0 : (0 : ℝ) ≤ flatRestBound Y := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hradius : flatCountRadius Y = 4*sqrt (lambda Y)*flatRadius Y := by
    rw [flatCountRadius,sqrt_mul hlam0.le,flatRadius]
    ring
  have hbudget : |(z : ℝ)-(profileIndex Y : ℝ)| ≤
      (4*flatRadius Y+1)*sqrt (lambda Y) := by rw [hradius] at hdist; nlinarith
  have hrad := flatRadiusLeNu hnu
  have hprod := mul_le_mul_of_nonneg_right hνroot hroot.le
  have hcoef := mul_le_mul_of_nonneg_right
    (show 4*flatRadius Y+1 ≤ 5*nu Y^3 by linarith) hroot.le
  have hsq := sq_sqrt hlam0.le
  have hcap : (4*flatRadius Y+1)*sqrt (lambda Y) ≤ lambda Y/20 := by nlinarith
  have hsmallDist := abs_le.mp (hbudget.trans hcap)
  have hbandLo : 3*(profileIndex Y : ℝ)/4-1 ≤ (z : ℝ) := by linarith
  have hbandHi : (z : ℝ) ≤ 5*(profileIndex Y : ℝ)/4+1 := by
    have hV0 : (0 : ℝ) ≤ profileIndex Y := Nat.cast_nonneg _
    linarith
  have hrootScale := sqrtFloorScaleBound (show 1 ≤ profileIndex Y by omega) hVhi
  have hrad0 : 0 ≤ flatRadius Y := sqrt_nonneg _
  have hscaled : |(z : ℝ)-(profileIndex Y : ℝ)| ≤
      16*(flatRadius Y+1)*sqrt (profileIndex Y : ℝ) := by
    calc
      _ ≤ (4*flatRadius Y+1)*sqrt (lambda Y) := hbudget
      _ ≤ (4*flatRadius Y+1)*(2*sqrt (profileIndex Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hrootScale (by positivity)
      _ ≤ 16*(flatRadius Y+1)*sqrt (profileIndex Y : ℝ) := by
        nlinarith [mul_nonneg hrad0 (sqrt_nonneg (profileIndex Y : ℝ))]
  have hcover := rootStepCoverOfDistance hK.widthPos
    (show 0 ≤ 16*(flatRadius Y+1) by positivity) (profileIndex Y) z hscaled
  have hr : ⌈3*(16*(flatRadius Y+1))/c⌉₊ = flatSteps c Y := by
    unfold flatSteps
    congr 1
    ring
  exact ⟨hbandLo,hbandHi,by simpa only [hr] using hcover.1,
    by simpa only [hr] using hcover.2⟩

/-- Paper: prop:positive (Proposition F.32), the real flat comparison
factor controls every slope in the full good-event interval.
-/
theorem flatZoneSlopeBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ z : ℕ,
      poissonMean s Y-flatCountRadius Y-1 ≤ (z : ℝ) →
      (z : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 →
        initialSlope s Y/(2*Γ^2)^(flatSteps c Y) ≤ s z ∧
        s z ≤ (2*Γ^2)^(flatSteps c Y)*initialSlope s Y := by
  filter_upwards [flatZoneCoveredEventually hK hs,
    profileIndexTendsto.eventually (hK.centeredMultiplicativeSlopeBoundsEventually hs)]
      with Y hzone hslopes
  intro z hlo hhi
  have hg := hzone z hlo hhi
  exact hslopes z (flatSteps c Y) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2

/-- Paper: prop:positive (Proposition F.32), the omitted remainder
fits inside the actual short root window at every good counter value.
-/
theorem flatRestFitsWindowEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ z : ℕ,
      poissonMean s Y-flatCountRadius Y-1 ≤ (z : ℝ) →
      (z : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 →
        (flatRestBound Y : ℝ) ≤ c*sqrt (z : ℝ) := by
  have hratio := cubicLogOverRootTendsto.eventually
    (ge_mem_nhds (div_pos hK.widthPos (by norm_num : (0 : ℝ) < 10)))
  filter_upwards [flatZoneCoveredEventually hK hs,hratio,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    profileIndexTendsto.eventually_ge_atTop 40] with Y hzone hratio hlam hnu hV
  intro z hlo hhi
  have hz := (hzone z hlo hhi).1
  have hroot : 0 < sqrt (lambda Y) := sqrt_pos.mpr (by linarith)
  have hratio' : nu Y^3 ≤ (c/10)*sqrt (lambda Y) := (div_le_iff₀ hroot).mp hratio
  have hfloor : lambda Y ≤ (profileIndex Y : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hrootScale := sqrtFloorScaleBound (show 1 ≤ profileIndex Y by omega) hfloor
  have hrootLower := sqrtLowerBoundInCentralRange hV hz
  have hfirst := mul_le_mul_of_nonneg_left hrootScale hK.widthPos.le
  have hsecond := mul_le_mul_of_nonneg_left hrootLower hK.widthPos.le
  have hrest := (flatRestBoundBounds hnu).2
  have hnonneg : 0 ≤ c*sqrt (profileIndex Y : ℝ) := mul_nonneg hK.widthPos.le (sqrt_nonneg _)
  nlinarith

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatZoneCoveredEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatZoneSlopeBoundsEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatRestFitsWindowEventually
