import LambertDigits.Profiles.Adaptive.PositiveCentralImagesModel

/-! # The genuine conditioned Poisson coordinates in the the corresponding statement tower
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower

/-- Paper: prop:positive (Proposition F.32), every pair of actual
central profile values lies in the displayed full range, uniformly in
all allowed arithmetic remainders and both monotonicity directions.
-/
theorem centralImageDiameterEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) →
      ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ w ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
        |(ψ (z+b) : ℝ)-(ψ (w+b) : ℝ)| ≤ centralRange c Γ s Y := by
  filter_upwards [centralVariationBoundsEventually hK hs,initialSlopePositiveEventually hs]
    with Y hvariation hsY
  intro b hb
  have hF : 0 ≤ comparisonFactor c Γ s Y :=
    zero_le_one.trans (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have hu : 0 ≤ radius s Y := sqrt_nonneg _
  have hordered : ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y),
      ∀ w ∈ LambertDigits.Foundations.Entropy.poissonCentral (poissonMean s Y) (radius s Y), z ≤ w →
      variation ψ (z+b) (w+b) ≤ centralRange c Γ s Y := by
    intro z hz w hw hzw
    have hv := (hvariation z hz w hw hzw b hb).2
    have hz' := abs_le.mp ((LambertDigits.Foundations.Entropy.mem_poisson_central _ _ z).mp hz)
    have hw' := abs_le.mp ((LambertDigits.Foundations.Entropy.mem_poisson_central _ _ w).mp hw)
    have hd : (w : ℝ)-(z : ℝ) ≤ 2*radius s Y*sqrt (poissonMean s Y) := by linarith
    have hm := mul_le_mul_of_nonneg_left hd (mul_nonneg hF hsY.le)
    have hnonneg : 0 ≤ comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*
        sqrt (poissonMean s Y) := by positivity
    unfold centralRange
    nlinarith
  intro z hz w hw
  rcases le_total z w with hzw | hwz
  · have h := hordered z hz w hw hzw
    simpa only [variation, abs_sub_comm] using h
  · exact hordered w hw z hz hwz

/-- Paper: prop:positive (Proposition F.32), the actual central
image range is nonnegative at every sufficiently large scale.
-/
theorem centralRangeNonnegEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ centralRange c Γ s Y := by
  filter_upwards [initialSlopePositiveEventually hs] with Y hsY
  have hF : 0 ≤ comparisonFactor c Γ s Y :=
    zero_le_one.trans (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have hu : 0 ≤ radius s Y := sqrt_nonneg _
  have he : 0 ≤ comparisonError c s Y := by unfold comparisonError; positivity
  unfold centralRange
  positivity

/-- Paper: prop:positive (Proposition F.32), the exact conditioned
Poisson image supplies every tower coordinate. Its support, complete
plateau masses, range, and interval cap are all the actual ones.
-/
theorem centralImageModelsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∃ hmu : 0 < poissonMean s Y, ∃ hu : 2 ≤ radius s Y,
      ∀ b : ℕ, (b : ℝ) ≤ sqrt (poissonMean s Y) → ∀ t : ℝ, 0 < t →
        Nonempty (FiniteImageModel (LambertDigits.Foundations.Entropy.poissonCentralSample hmu hu)
          (fun z => ψ (z+b)) (centralRange c Γ s Y) t (centralStep s Y)
          (intervalCap c Γ s Y)) := by
  filter_upwards [centralImageDiameterEventually hK hs,centralRangeNonnegEventually hK hs,
    centralPoissonIntervalCapEventually hK hs,intervalCapBoundsEventually hK hs,
    (poissonMeanTendsto hK hs).eventually_gt_atTop 0,
    (radiusTendsto hK hs).eventually_ge_atTop 2]
    with Y hdiam hR hcap htheta hmu hu
  refine ⟨hmu, hu, ?_⟩
  intro b hb t ht
  apply finiteImageModelExists (LambertDigits.Foundations.Entropy.poissonCentralSample hmu hu)
    (fun z => ψ (z+b)) hR ht (le_trans zero_le_one (le_max_left _ _)) htheta.1.le
  · exact hdiam b hb
  · exact hcap b hb

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralImageDiameterEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralRangeNonnegEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralImageModelsEventually
