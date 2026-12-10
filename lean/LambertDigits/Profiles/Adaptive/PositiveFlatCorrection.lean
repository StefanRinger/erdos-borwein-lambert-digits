import LambertDigits.Profiles.Adaptive.PositiveFlatGeometry
import LambertDigits.Profiles.Adaptive.PositiveJumps

/-! # The binary correction on the actual short flat window -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual profile correction.
-/
def positiveCorrection (ψ : ℕ → ℤ) (a z : ℕ) : ℤ := ψ a-ψ z

/-- Paper: prop:positive (Proposition F.32), one genuine short
root-window application gives the two-point alphabet on an increasing tail.
-/
theorem ProfileClass.binaryCorrectionOnWindow
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Set.Ici N))
    {z r : ℕ} (hN : N ≤ z) (hwin : (r : ℝ) ≤ c*sqrt (z : ℝ))
    (hsmall : Γ*s z*(r : ℝ)+1 < 2) :
    positiveCorrection ψ (z+r) z = 0 ∨ positiveCorrection ψ (z+r) z = 1 := by
  by_cases hr : r = 0
  · left
    simp [hr,positiveCorrection]
  have hlt : z < z+r := by omega
  have hmono : ψ z ≤ ψ (z+r) := hm hN (hN.trans (Nat.le_add_right _ _)) hlt.le
  have hwindow : ((z+r : ℕ) : ℝ) ≤ (z : ℝ)+c*sqrt (z : ℝ) := by
    push_cast
    linarith
  have hupper := (hK.window z hN z (z+r) le_rfl hlt hwindow).2
  have hdiff : ((z+r : ℕ) : ℝ)-(z : ℝ) = (r : ℝ) := by push_cast; ring
  rw [hdiff] at hupper
  have hreal : ((ψ (z+r)-ψ z : ℤ) : ℝ) < 2 := by
    have h := (le_abs_self ((ψ (z+r) : ℝ)-(ψ z : ℝ))).trans_lt (hupper.trans_lt hsmall)
    simpa only [Int.cast_sub] using h
  have hint : ψ (z+r)-ψ z < 2 := by exact_mod_cast hreal
  unfold positiveCorrection
  omega

namespace Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual good-event
correction is binary on every flat scale, for an increasing profile.
-/
theorem flatBinaryCorrectionEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (hm : MonotoneOn ψ (Set.Ici N)) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ z r : ℕ, |(z : ℝ)-poissonMean s Y| ≤ flatCountRadius Y →
        r ≤ flatRestBound Y →
          positiveCorrection ψ (z+r) z = 0 ∨ positiveCorrection ψ (z+r) z = 1 := by
  filter_upwards [flatZoneCoveredEventually hK hs,flatZoneSlopeBoundsEventually hK hs,
    flatRestFitsWindowEventually hK hs,flatUnitVariationEventually hK,
    profileIndexTendsto.eventually_ge_atTop (2*(N+1))]
      with Y hzone hslopes hfits hsmall hVN
  intro hflat z r hz hr
  have hR0 : (0 : ℝ) ≤ flatRestBound Y := Nat.cast_nonneg _
  have hcount := abs_le.mp hz
  have hlo : poissonMean s Y-flatCountRadius Y-1 ≤ (z : ℝ) := by linarith
  have hhi : (z : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 := by
    linarith
  have hband := (hzone z hlo hhi).1
  have hVNr : 2*((N : ℝ)+1) ≤ (profileIndex Y : ℝ) := by exact_mod_cast hVN
  have hNz : N ≤ z := by exact_mod_cast (show (N : ℝ) ≤ (z : ℝ) by linarith)
  have hwin : (r : ℝ) ≤ c*sqrt (z : ℝ) :=
    (show (r : ℝ) ≤ flatRestBound Y by exact_mod_cast hr).trans (hfits z hlo hhi)
  have hslope := (hslopes z hlo hhi).2
  have hΓ : 0 ≤ Γ := by linarith [hK.gammaGeOne]
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hslope hΓ) (Nat.cast_nonneg r)
  have hlarge := hsmall hflat r hr
  have hcomparison : Γ*s z*(r : ℝ)+1 < 2 := by
    unfold flatFactor at hlarge
    nlinarith
  exact hK.binaryCorrectionOnWindow hm hNz hwin hcomparison

/-- Paper: prop:positive (Proposition F.32), a single sign is chosen
before the scale and the source. It gives the actual binary correction
alphabet for either eventual monotonicity direction.
-/
theorem flatSignedBinaryCorrectionEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
        ∀ z r : ℕ, |(z : ℝ)-poissonMean s Y| ≤ flatCountRadius Y →
          r ≤ flatRestBound Y →
            positiveCorrection ψ (z+r) z = 0 ∨ positiveCorrection ψ (z+r) z = ε := by
  rcases hK.monotoneTail with hm | ha
  · exact ⟨1,Or.inl rfl,flatBinaryCorrectionEventually hK hs hm⟩
  · have hm : MonotoneOn (fun n => -ψ n) (Set.Ici N) := by
      intro a ha' b hb hab
      exact neg_le_neg (ha ha' hb hab)
    refine ⟨-1,Or.inr rfl,?_⟩
    filter_upwards [flatBinaryCorrectionEventually hK.neg hs hm] with Y hY
    intro hflat z r hz hr
    have h := hY hflat z r hz hr
    simp only [positiveCorrection] at h ⊢
    omega

/-- Paper: prop:positive (Proposition F.32), the real flat interval
has both compared variation bounds, including the complete chain error.
-/
theorem flatZoneVariationBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ a b : ℕ, a ≤ b →
      poissonMean s Y-flatCountRadius Y-1 ≤ (a : ℝ) →
      (b : ℝ) ≤ poissonMean s Y+flatCountRadius Y+(flatRestBound Y : ℝ)+1 →
        initialSlope s Y/flatFactor c Γ Y*((b : ℝ)-(a : ℝ))-(2*(flatSteps c Y : ℝ)+1) ≤
          variation ψ a b ∧
        variation ψ a b ≤ flatFactor c Γ Y*initialSlope s Y*((b : ℝ)-(a : ℝ))+
          (2*(flatSteps c Y : ℝ)+1) := by
  filter_upwards [flatZoneCoveredEventually hK hs,
    profileIndexTendsto.eventually (hK.centeredVariationBoundsEventually hs)]
      with Y hzone hvariation
  intro a b hab hlo hhi
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha := hzone a hlo (habR.trans hhi)
  have hb := hzone b (hlo.trans habR) hhi
  exact hvariation a b (flatSteps c Y) ha.1 hb.2.1 hab ha.2.2.2 hb.2.2.1

end Adaptive
end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatSignedBinaryCorrectionEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatZoneVariationBoundsEventually
