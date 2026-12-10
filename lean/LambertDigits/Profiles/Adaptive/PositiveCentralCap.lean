import LambertDigits.Profiles.Adaptive.PositiveCentralBand
import LambertDigits.Profiles.Adaptive.PositiveCenteredVariation

/-! # The actual central profile fiber cap of Proposition
-/

noncomputable section
open Filter Real Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), F=Gamma Q^r for the
literal rounded central comparison length.
-/
def comparisonFactor (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  Γ*(2*Γ^2)^(comparisonSteps (12/c) s Y)

/-- Paper: prop:positive (Proposition F.32), the complete additive error e_r.
-/
def comparisonError (c : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  2*(comparisonSteps (12/c) s Y : ℝ)+1

/-- Paper: prop:positive (Proposition F.32), the actual central interval cap.
-/
def intervalCap (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  18*comparisonError c s Y*comparisonFactor c Γ s Y /
    effectiveSpread (poissonMean s) s Y

/-- Paper: prop:positive (Proposition F.32), the chosen central slope is
strictly positive at every sufficiently large real scale.
-/
theorem initialSlopePositiveEventually {s : ℕ → ℝ} (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, 0 < initialSlope s Y := by
  have h := (hs.comp profileIndexTendsto).eventually_gt_atTop 0
  filter_upwards [h] with Y hY
  change 0 < initialSlope s Y*sqrt (profileIndex Y : ℝ) at hY
  by_contra hn
  exact (not_le_of_gt hY)
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sqrt_nonneg _))

/-- Paper: prop:positive (Proposition F.32), the exact positive
comparison factor is at least one, on every scale.
-/
theorem comparisonFactorGeOne {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (c : ℝ) (s : ℕ → ℝ) (Y : ℝ) : 1 ≤ comparisonFactor c Γ s Y := by
  have hQ : 1 ≤ 2*Γ^2 := by nlinarith
  have hp := one_le_pow₀ hQ (n := comparisonSteps (12/c) s Y)
  unfold comparisonFactor
  nlinarith

/-- Paper: prop:positive (Proposition F.32), the full lower and upper
profile variation on the actual central Poisson interval and every
allowed arithmetic translate. No comparison hypothesis remains.
-/
theorem centralVariationBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ w ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y), z ≤ w →
      ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) →
        initialSlope s Y/comparisonFactor c Γ s Y*((w : ℝ)-(z : ℝ))-
          comparisonError c s Y ≤ variation ψ (z+b) (w+b) ∧
        variation ψ (z+b) (w+b) ≤ comparisonFactor c Γ s Y*initialSlope s Y*
          ((w : ℝ)-(z : ℝ))+comparisonError c s Y := by
  filter_upwards [centralZoneCoveredEventually hK hs,centralZoneUpperEventually hK hs,
    profileIndexTendsto.eventually (hK.centeredVariationBoundsEventually hs)]
      with Y hzone hupper hvariation
  intro z hz w hw hzw b hb
  have hz' := hzone z hz b hb
  have hw' := hzone w hw b hb
  have h := hvariation (z+b) (w+b) (comparisonSteps (12/c) s Y)
    hz'.1 (hupper w hw b hb) (Nat.add_le_add_right hzw b)
    hz'.2.2.2 hw'.2.2.1
  have hdiff : ((w+b : ℕ) : ℝ)-((z+b : ℕ) : ℝ) = (w : ℝ)-(z : ℝ) := by
    push_cast
    ring
  simpa only [initialSlope,comparisonFactor,comparisonError,hdiff] using h

/-- Paper: prop:positive (Proposition F.32), the actual central interval
mass bound, uniform over the target interval and every allowed remainder.
-/
theorem centralPoissonIntervalCapEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) → ∀ a : ℝ,
      (∑ z ∈ (LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y)).filter
        (fun z => a ≤ (ψ (z+b) : ℝ) ∧ (ψ (z+b) : ℝ) ≤ a+max 1 (initialSlope s Y)),
        LambertDigits.Foundations.Entropy.poissonCentralWeight (poissonMean s Y) (radius s Y) z) ≤
          intervalCap c Γ s Y := by
  filter_upwards [centralVariationBoundsEventually hK hs,initialSlopePositiveEventually hs,
    (poissonMeanTendsto hK hs).eventually_ge_atTop 1,
    (radiusTendsto hK hs).eventually_ge_atTop 2] with Y hvariation hsY hmu hu
  intro b hb a
  have he : 1 ≤ comparisonError c s Y := by
    unfold comparisonError
    have h := Nat.cast_nonneg (α := ℝ) (comparisonSteps (12/c) s Y)
    linarith
  exact positivePoissonIntervalMass ψ b (comparisonFactorGeOne hK.gammaGeOne c s Y)
    hsY he hmu hu (fun z hz w hw hzw => (hvariation z hz w hw hzw.le b hb).1) a

/-- Paper: prop:positive (Proposition F.32), the complete actual cap
18e_r F/A tends to zero through every real scale.
-/
theorem intervalCapTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (intervalCap c Γ s) atTop (𝓝 0) := by
  have h := actualComparisonCapTendsto hK hs
    (K := 12/c) (G := Γ) (Q := 2*Γ^2)
    (div_nonneg (by norm_num) hK.widthPos.le)
    (by linarith [hK.gammaGeOne]) (by nlinarith [hK.gammaGeOne])
  change Tendsto (fun Y => intervalCap c Γ s Y) atTop (𝓝 0)
  simpa only [intervalCap,comparisonError,comparisonFactor,mul_assoc] using h

/-- Paper: prop:positive (Proposition F.32), the central cap is a
strictly positive number below one at all sufficiently large scales.
-/
theorem intervalCapBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, 0 < intervalCap c Γ s Y ∧ intervalCap c Γ s Y < 1 := by
  have hsmall := (intervalCapTendsto hK hs).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall,initialSlopePositiveEventually hs,
    (poissonMeanTendsto hK hs).eventually_gt_atTop 0] with Y hsmall hsY hmu
  refine ⟨?_,hsmall⟩
  have hF : 0 < comparisonFactor c Γ s Y :=
    lt_of_lt_of_le zero_lt_one (comparisonFactorGeOne hK.gammaGeOne c s Y)
  unfold intervalCap effectiveSpread comparisonError
  positivity

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralVariationBoundsEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralPoissonIntervalCapEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.intervalCapTendsto
