import LambertDigits.Profiles.Adaptive.PositiveFlatCorrection

/-! # The finite jump cover of the literal flat count interval -/

noncomputable section
open Filter Real Finset
open scoped Topology Classical

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the first integer in
the enlarged flat count interval.
-/
def flatLower (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  ⌈poissonMean s Y-flatCountRadius Y-1⌉₊

/-- Paper: prop:positive (Proposition F.32), the last integer in
the enlarged flat count interval.
-/
def flatUpper (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  ⌊poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1⌋₊

/-- Paper: prop:positive (Proposition F.32), every possible changed
count on the good event belongs to this single deterministic finite cover.
-/
def flatJumpCover (ψ : ℕ → ℤ) (s : ℕ → ℝ) (Y : ℝ) : Finset ℕ :=
  PositiveJump.jumpCover ψ (flatLower s Y) (flatUpper s Y) (flatRestBound Y)

/-- Paper: prop:positive (Proposition F.32), the exact finite jump
budget before its asymptotic simplification.
-/
def flatJumpBudget (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  (flatRestBound Y : ℝ) *
    (flatFactor c Γ Y * initialSlope s Y *
      (2*flatCountRadius Y+(flatRestBound Y : ℝ)+2)+(2*(flatSteps c Y : ℝ)+1))

/-- Paper: prop:positive (Proposition F.32), integer endpoints remain
inside the actual enlarged interval and contain its center.
-/
theorem flatEndpointBounds {s : ℕ → ℝ} {Y : ℝ}
    (hmean : 0 ≤ poissonMean s Y) (hrad : 1 ≤ flatCountRadius Y) :
    flatLower s Y ≤ flatUpper s Y ∧
    poissonMean s Y-flatCountRadius Y-1 ≤ (flatLower s Y : ℝ) ∧
    (flatUpper s Y : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 ∧
    (flatUpper s Y : ℝ)-(flatLower s Y : ℝ) ≤
      2*flatCountRadius Y+(flatRestBound Y : ℝ)+2 := by
  have hlo : poissonMean s Y-flatCountRadius Y-1 ≤ (flatLower s Y : ℝ) := Nat.le_ceil _
  have hhi : (flatUpper s Y : ℝ) ≤
      poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 :=
    Nat.floor_le (by positivity)
  have hmidL : flatLower s Y ≤ ⌊poissonMean s Y⌋₊ := by
    apply Nat.ceil_le.mpr
    have h := Nat.lt_floor_add_one (poissonMean s Y)
    linarith
  have hmidU : ⌊poissonMean s Y⌋₊ ≤ flatUpper s Y := by
    apply Nat.le_floor
    have h := Nat.floor_le hmean
    have hR : (0 : ℝ) ≤ flatRestBound Y := Nat.cast_nonneg _
    linarith
  exact ⟨hmidL.trans hmidU,hlo,hhi,by linarith⟩

/-- Paper: prop:positive (Proposition F.32), no independence is
required for the remainder in the deterministic good-event jump cover.
-/
theorem flatCorrectionMemJumpCover (ψ : ℕ → ℤ) (s : ℕ → ℝ) (Y : ℝ)
    {z r : ℕ} (hz : |(z : ℝ)-poissonMean s Y| ≤ flatCountRadius Y)
    (hr : r ≤ flatRestBound Y) (hne : positiveCorrection ψ (z+r) z ≠ 0) :
    z ∈ flatJumpCover ψ s Y := by
  have hcount := abs_le.mp hz
  have hlo : flatLower s Y ≤ z := Nat.ceil_le.mpr (by linarith)
  have hhi : z+r ≤ flatUpper s Y := by
    apply Nat.le_floor
    have hrR : (r : ℝ) ≤ flatRestBound Y := by exact_mod_cast hr
    push_cast
    linarith
  have hne' : ψ (z+r) ≠ ψ z := by
    intro he
    exact hne (by simp [positiveCorrection,he])
  exact PositiveJump.changeMemJumpCover hlo hhi hr hne'

/-- Paper: prop:positive (Proposition F.32), the genuine count
radius is eventually at least one.
-/
theorem flatCountRadiusGeOneEventually : ∀ᶠ Y : ℝ in atTop, 1 ≤ flatCountRadius Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp nu_tendsto).eventually_ge_atTop 1]
      with Y hlam hlog
  change 1 ≤ lambda Y at hlam
  change 1 ≤ log (nu Y) at hlog
  have hprod : 1 ≤ lambda Y*log (nu Y) := by nlinarith
  have hroot : 1 ≤ sqrt (lambda Y*log (nu Y)) := by
    simpa using sqrt_le_sqrt hprod
  unfold flatCountRadius
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual finite jump
cover has the stated variation budget under the root-window hypothesis.
-/
theorem flatJumpCardBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      ((flatJumpCover ψ s Y).card : ℝ) ≤ flatJumpBudget c Γ s Y := by
  filter_upwards [flatCountRadiusGeOneEventually,
    flatZoneCoveredEventually hK hs,flatZoneVariationBoundsEventually hK hs,
    profileIndexTendsto.eventually_ge_atTop (2*(N+1)),initialSlopeNonneg hK]
      with Y hrad hzone hvariation hVN hs0
  have hmean : 0 ≤ poissonMean s Y := sum_nonneg (fun _ _ => by positivity)
  obtain ⟨hab,hlo,hhi,hwidth⟩ := flatEndpointBounds hmean hrad
  have haR : (flatLower s Y : ℝ) ≤ flatUpper s Y := by exact_mod_cast hab
  have haBand := (hzone (flatLower s Y) hlo (haR.trans hhi)).1
  have hVN' : 2*((N : ℝ)+1) ≤ profileIndex Y := by exact_mod_cast hVN
  have hN : N ≤ flatLower s Y := by
    exact_mod_cast (show (N : ℝ) ≤ flatLower s Y by linarith)
  have hmono : MonotoneOn ψ (Set.Icc (flatLower s Y) (flatUpper s Y)) ∨
      AntitoneOn ψ (Set.Icc (flatLower s Y) (flatUpper s Y)) := by
    rcases hK.monotoneTail with hm | ha
    · left
      intro a ha b hb hab
      exact hm (hN.trans ha.1) (hN.trans hb.1) hab
    · right
      intro a ha' b hb hab
      exact ha (hN.trans ha'.1) (hN.trans hb.1) hab
  have hjump := PositiveJump.jumpSitesCardLeVariation hab hmono
  have hvar := (hvariation (flatLower s Y) (flatUpper s Y) hab hlo hhi).2
  have hfactor : 0 ≤ flatFactor c Γ Y := by
    unfold flatFactor
    have hΓ := hK.gammaGeOne
    positivity
  have hwidth' := mul_le_mul_of_nonneg_left hwidth (mul_nonneg hfactor hs0)
  have hbound : ((PositiveJump.jumpSites ψ (flatLower s Y) (flatUpper s Y)).card : ℝ) ≤
      flatFactor c Γ Y*initialSlope s Y*
        (2*flatCountRadius Y+(flatRestBound Y : ℝ)+2)+(2*(flatSteps c Y : ℝ)+1) := by
    change _ ≤ variation ψ _ _ at hjump
    linarith
  have hcover := PositiveJump.jumpCoverCardBound ψ
    (flatLower s Y) (flatUpper s Y) (flatRestBound Y)
  have hcoverR : ((flatJumpCover ψ s Y).card : ℝ) ≤ (flatRestBound Y : ℝ)*
      ((PositiveJump.jumpSites ψ (flatLower s Y) (flatUpper s Y)).card : ℝ) := by
    exact_mod_cast hcover
  exact hcoverR.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatCorrectionMemJumpCover
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatJumpCardBoundEventually
