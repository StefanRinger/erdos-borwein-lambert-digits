import LambertDigits.Profiles.Adaptive.PositivePivotParameters

/-! # The complete later-range budget at the literal adaptive pivot gap -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower

/-- Paper: prop:positive (Proposition F.32), the actual normalized
later-range cost, with the full additive central comparison error.
-/
def pivotNormalizedTail (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  baseWeight B (blockMargin s Y)+
    2*((4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
      comparisonError c s Y)/max 1 (initialSlope s Y))*baseWeight B (pivotGap B c Γ s Y)

/-- Paper: prop:positive (Proposition F.32), rounding the full
FuA logarithm pays for the actual later central range.
-/
theorem pivotNormalizedTailBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      pivotNormalizedTail B c Γ s Y ≤ 11*baseWeight B (blockMargin s Y) := by
  filter_upwards [centralRangeRatioLeGapScaleEventually hK hs,
    (radiusTendsto hK hs).eventually_gt_atTop 0,
    (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0]
    with Y hR hu hA
  have hF : 0 < comparisonFactor c Γ s Y :=
    lt_of_lt_of_le zero_lt_one (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have hx : 0 < comparisonFactor c Γ s Y*radius s Y*effectiveSpread (poissonMean s) s Y := by positivity
  have hscale := baseWeightCeilingLogScale hB hx (blockMargin s Y+6)
  have hscale' : comparisonFactor c Γ s Y*radius s Y*effectiveSpread (poissonMean s) s Y*
      baseWeight B (pivotGap B c Γ s Y) ≤ baseWeight B (blockMargin s Y+6) := by
    simpa only [pivotGap,Nat.add_assoc] using hscale
  have htail := hscale'.trans (baseWeightAntitone hB (by omega : blockMargin s Y ≤ blockMargin s Y+6))
  have hR' := mul_le_mul_of_nonneg_right hR (baseWeightPositive hB (pivotGap B c Γ s Y)).le
  unfold pivotNormalizedTail
  nlinarith

/-- Paper: prop:positive (Proposition F.32), the full normalized
later-range and target-width cost tends to zero.
-/
theorem pivotNormalizedTailTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (pivotNormalizedTail B c Γ s) atTop (𝓝 0) := by
  have hmajor := (blockMarginWeightTendsto hK hs hB).const_mul (11 : ℝ)
  simp only [mul_zero] at hmajor
  apply squeeze_zero' _ (pivotNormalizedTailBoundEventually hK hs hB) hmajor
  filter_upwards [initialSlopeNonneg hK] with Y hs0
  have hF : 0 ≤ comparisonFactor c Γ s Y :=
    zero_le_one.trans (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have hu : 0 ≤ radius s Y := sqrt_nonneg _
  have he : 0 ≤ comparisonError c s Y := by unfold comparisonError; positivity
  have hq : 0 < max 1 (initialSlope s Y) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold pivotNormalizedTail
  exact add_nonneg (baseWeightPositive hB _).le
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by positivity) hq.le))
      (baseWeightPositive hB _).le)

/-- Paper: prop:positive (Proposition F.32), the actual target
width plus all later pivot ranges fits inside q0 times the current weight.
-/
theorem pivotSeparationEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      baseWeight B (blockMargin s Y)+
        2*(4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
          comparisonError c s Y)*baseWeight B (pivotGap B c Γ s Y) <
      max 1 (initialSlope s Y) := by
  filter_upwards [(pivotNormalizedTailTendsto hK hs hB).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hsmall
  have hq : 1 ≤ max 1 (initialSlope s Y) := le_max_left _ _
  have hqp : 0 < max 1 (initialSlope s Y) := zero_lt_one.trans_le hq
  have h := mul_lt_mul_of_pos_right hsmall hqp
  have he : pivotNormalizedTail B c Γ s Y*max 1 (initialSlope s Y) =
      max 1 (initialSlope s Y)*baseWeight B (blockMargin s Y)+
        2*(4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
          comparisonError c s Y)*baseWeight B (pivotGap B c Γ s Y) := by
    unfold pivotNormalizedTail
    field_simp [hqp.ne'] <;> ring
  rw [he,one_mul] at h
  have hbase := mul_le_mul_of_nonneg_right hq (baseWeightPositive hB (blockMargin s Y)).le
  simp only [one_mul] at hbase
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.pivotNormalizedTailTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.pivotSeparationEventually
