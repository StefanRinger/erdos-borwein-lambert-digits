import LambertDigits.Foundations.Analytic.RealCoverageWeightedLoss
import LambertDigits.Foundations.Analytic.RealCoverageNormalization
import LambertDigits.Foundations.Analytic.RealCoverageWindows

/-! Literal real the corresponding statement normalization and error closure.  Every term is
the concrete formula in RealCoverageParameters; there is no coverage premise.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the actual finite model loss is nonnegative.
-/
theorem modelLossNonneg (scale mean : ℝ → ℝ) {angle : ℝ} (hangle : 0 ≤ angle) (Y : ℝ) :
    0 ≤ modelLoss scale mean angle Y := by
  have hr := (roughnessPos scale Y).le
  have hc := centralPoissonConstant_pos.le
  unfold modelLoss
  positivity

/-- Paper: lem:coverage (Lemma F.18), all three literal Poisson model losses vanish on real scales.
-/
theorem modelLossTendstoZero (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 < angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (modelLoss scale mean angle) atTop (𝓝 0) := by
  have hfirst := (inverseReserveScaleTendstoZero scale mean hscale hmean).const_mul (14 * angle)
  have hlast := (inverseReserveScaleTendstoZero scale mean hscale hmean).const_mul
    (16 * angle / centralPoissonConstant)
  have hexp := noHitScaleTendstoZero scale hscale
    (div_pos centralPoissonConstant_pos (by positivity : (0 : ℝ) < 4 * angle))
  have h := (hfirst.add hexp).add hlast
  simp only [mul_zero, zero_add, add_zero] at h
  apply h.congr'
  filter_upwards with Y
  unfold modelLoss
  ring

/-- Paper: lem:coverage (Lemma F.18), the actual membership mask loss is eventually nonnegative.
-/
theorem maskLossNonnegEventually (a κ : ℝ) (scale mean : ℝ → ℝ) {angle C : ℝ}
    (hangle : 0 < angle) (hC : 0 ≤ C) (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ maskLoss a κ scale mean angle C Y := by
  filter_upwards [memberOutBoundNonnegEventually scale hscale hC] with Y hp
  have hr := (roughnessPos scale Y).le
  have hc := (paperReserveConstant_pos hangle).le
  unfold maskLoss
  positivity

/-- Paper: lem:coverage (Lemma F.18), both literal membership-mask losses vanish on real scales.
-/
theorem maskLossTendstoZero (a κ : ℝ) (scale mean : ℝ → ℝ) {angle C : ℝ}
    (ha : 1 < a) (hκ : 0 < κ) (hangle : 0 < angle) (hC : 0 ≤ C)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (maskLoss a κ scale mean angle C) atTop (𝓝 0) := by
  have hfirst := memberOutBoundRoughnessStepTendstoZero a κ scale mean ha hκ hscale hmean hC
  have hsecond := (memberOutBoundTendstoZero scale hscale hC).div_const (paperReserveConstant angle)
  unfold maskLoss
  simpa only [zero_div, add_zero] using hfirst.add hsecond

/-- Paper: lem:coverage (Lemma F.18), the exact full-bottom lower factor tends to the literal angle.
-/
theorem countLowerTendsto (a κ : ℝ) (scale mean : ℝ → ℝ) {angle C : ℝ}
    (ha : 1 < a) (hκ : 0 < κ) (hangle : 0 < angle) (hC : 0 ≤ C)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (countLower a κ scale mean angle C) atTop (𝓝 angle) := by
  have hcount := fullBottomCountNormalizedTendsto a κ scale mean ha hκ hangle.le hscale hmean
  have hmodel := (modelLossTendstoZero scale mean hangle hscale hmean).const_sub 1
  have hmask := maskLossTendstoZero a κ scale mean ha hκ hangle hC hscale hmean
  unfold countLower
  simpa only [sub_zero, mul_one] using (hcount.mul hmodel).sub hmask

/-- Paper: lem:coverage (Lemma F.18), the real Poisson model factor is eventually positive.
-/
theorem modelLossLtOneEventually (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 < angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, modelLoss scale mean angle Y < 1 :=
  (modelLossTendstoZero scale mean hangle hscale hmean).eventually_lt_const (by norm_num)

/-- Paper: lem:coverage (Lemma F.18), the literal retained-bottom lower factor is eventually positive.
-/
theorem countLowerPosEventually (a κ : ℝ) (scale mean : ℝ → ℝ) {angle C : ℝ}
    (ha : 1 < a) (hκ : 0 < κ) (hangle : 0 < angle) (hC : 0 ≤ C)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, 0 < countLower a κ scale mean angle C Y :=
  (countLowerTendsto a κ scale mean ha hκ hangle hC hscale hmean).eventually
    (eventually_gt_nhds hangle)

end LambertDigits.Foundations.Analytic.RealCoverage
