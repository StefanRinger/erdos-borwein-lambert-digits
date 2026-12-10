import LambertDigits.Profiles.Adaptive.PositiveBaseWeights
import LambertDigits.Profiles.Adaptive.PositiveCentralCap

/-! # The literal adaptive pivot gap in the end text

The fixed positive reserve is chosen as six. The logarithm uses the full
comparison factor F and the actual mean-based spread A, after D has been
chosen. All subsequent estimates retain the additive error e_r.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower

/-- Paper: prop:positive (Proposition F.32), the literal rounded
pivot spacing with a fixed positive base reserve.
-/
def pivotGap (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  ⌈logb (B : ℝ) (comparisonFactor c Γ s Y*radius s Y*
    effectiveSpread (poissonMean s) s Y)⌉₊+blockMargin s Y+6

/-- Paper: prop:positive (Proposition F.32), the block-margin
base weight tends to zero at the actual chi^(9/20) scale.
-/
theorem blockMarginWeightTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => baseWeight B (blockMargin s Y)) atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/(B : ℝ) by positivity)
    (show (1 : ℝ)/(B : ℝ) < 1 from (div_lt_one hB0).mpr hB1)).comp
      (blockMarginTendsto hK hs)
  simpa only [baseWeight,one_div_pow,Function.comp_def] using h

/-- Paper: prop:positive (Proposition F.32), the exact min/max
normalization of the full central range, with its additive error retained.
-/
theorem normalizedRangeBound (x v e : ℝ) (he : 0 ≤ e) :
    (x*v+e)/max 1 v ≤ x*min v 1+e := by
  have hq : 0 < max 1 v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : v = min v 1*max 1 v := by
    rcases le_total v 1 with h | h
    · rw [min_eq_left h,max_eq_left h,mul_one]
    · rw [min_eq_right h,max_eq_right h,one_mul]
  apply (div_le_iff₀ hq).mpr
  have heq : e ≤ e*max 1 v := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 v) he
  calc
    x*v+e ≤ x*v+e*max 1 v := add_le_add le_rfl heq
    _ = (x*min v 1+e)*max 1 v := by
      nlinarith [congrArg (fun w : ℝ => x*w) hv]

/-- Paper: prop:positive (Proposition F.32), the additive chain
error is already smaller than the full logarithmic gap scale FuA.
-/
theorem comparisonErrorLeGapScaleEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      comparisonError c s Y ≤ comparisonFactor c Γ s Y*radius s Y*
        effectiveSpread (poissonMean s) s Y := by
  filter_upwards [intervalCapBoundsEventually hK hs,
    (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0,
    (radiusTendsto hK hs).eventually_ge_atTop 1] with Y hcap hA hu
  have hF := comparisonFactorGeOne hK.gammaGeOne c s Y
  have he : 0 ≤ comparisonError c s Y := by unfold comparisonError; positivity
  have hsmall : 18*comparisonError c s Y*comparisonFactor c Γ s Y <
      effectiveSpread (poissonMean s) s Y := by
    simpa only [one_mul] using (div_lt_iff₀ hA).mp hcap.2
  have heF : comparisonError c s Y ≤ comparisonError c s Y*comparisonFactor c Γ s Y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hF he
  have heA : comparisonError c s Y ≤ effectiveSpread (poissonMean s) s Y := by
    nlinarith [mul_nonneg he (show 0 ≤ comparisonFactor c Γ s Y by linarith)]
  have hFu : 1 ≤ comparisonFactor c Γ s Y*radius s Y := by
    have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ comparisonFactor c Γ s Y by linarith)
    nlinarith
  exact heA.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hFu hA.le)

/-- Paper: prop:positive (Proposition F.32), the full normalized
central range is at most five times the chosen logarithmic gap scale.
-/
theorem centralRangeRatioLeGapScaleEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y)/max 1 (initialSlope s Y) ≤
      5*(comparisonFactor c Γ s Y*radius s Y*effectiveSpread (poissonMean s) s Y) := by
  filter_upwards [comparisonErrorLeGapScaleEventually hK hs] with Y he
  have h := normalizedRangeBound
    (4*comparisonFactor c Γ s Y*radius s Y*sqrt (poissonMean s Y))
    (initialSlope s Y) (comparisonError c s Y) (by unfold comparisonError; positivity)
  have hh :
      (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y)/max 1 (initialSlope s Y) ≤
      4*(comparisonFactor c Γ s Y*radius s Y*effectiveSpread (poissonMean s) s Y)+
        comparisonError c s Y := by
    simpa only [effectiveSpread,mul_assoc,mul_left_comm,mul_comm] using h
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralRangeRatioLeGapScaleEventually
