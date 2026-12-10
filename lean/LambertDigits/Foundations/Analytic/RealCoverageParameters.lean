import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Normality.Divergence.Exponential.BlockScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-! Literal real parameters for F.17.  The free input is the actual real
large scale and the actual Poisson mean.  No source, mean, or window is
rounded; the two floors and the tolerance ceiling are those in the paper. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic.RealCoverage

def logScale (scale : ℝ → ℝ) (Y : ℝ) : ℝ := Real.log (scale Y)
def dilation (scale : ℝ → ℝ) (Y : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt (logScale scale Y))⌋₊
def wordLength (scale : ℝ → ℝ) (Y : ℝ) : ℕ := ⌊scale Y ^ (2 : ℕ)⌋₊
def tolerance (scale : ℝ → ℝ) (Y : ℝ) : ℕ := ⌈logScale scale Y ^ (9 / 10 : ℝ)⌉₊
def cellHeight (mean : ℝ → ℝ) (Y : ℝ) : ℕ := poissonCellHeight (mean Y)
def roughness (scale : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∏ p ∈ (dilation scale Y).primesLE, (1 - (p : ℝ)⁻¹)
def blockStep (a κ : ℝ) (scale mean : ℝ → ℝ) (Y : ℝ) : ℕ :=
  atomGap a κ (cellHeight mean Y) (tolerance scale Y) + tolerance scale Y
def memberOutBound (scale : ℝ → ℝ) (C : ℝ) (Y : ℝ) : ℝ :=
  2 / (dilation scale Y : ℝ) + (10 * logScale scale Y + C) / (tolerance scale Y : ℝ)^2
def reserveThreshold (scale mean : ℝ → ℝ) (angle : ℝ) (Y : ℝ) : ℝ :=
  paperReserveConstant angle * roughness scale Y * (cellHeight mean Y : ℝ)
def fullCellCount (scale mean : ℝ → ℝ) (angle : ℝ) (Y : ℝ) : ℕ :=
  (paperCellNumbers angle (mean Y) (wordLength scale Y) (cellHeight mean Y)).card
def fullBottomCount (a κ : ℝ) (scale mean : ℝ → ℝ) (angle : ℝ) (Y : ℝ) : ℕ :=
  fullCellCount scale mean angle Y * (cellHeight mean Y / blockStep a κ scale mean Y)
def modelLoss (scale mean : ℝ → ℝ) (angle : ℝ) (Y : ℝ) : ℝ :=
  14 * angle / (roughness scale Y * (cellHeight mean Y : ℝ)) +
    Real.exp (-(centralPoissonConstant / (4 * angle)) *
      (roughness scale Y * (tolerance scale Y : ℝ))) +
    16 * angle / (roughness scale Y * (cellHeight mean Y : ℝ) * centralPoissonConstant)
def maskLoss (a κ : ℝ) (scale mean : ℝ → ℝ) (angle C : ℝ) (Y : ℝ) : ℝ :=
  memberOutBound scale C Y * roughness scale Y * (blockStep a κ scale mean Y : ℝ) +
    memberOutBound scale C Y / paperReserveConstant angle
def countLower (a κ : ℝ) (scale mean : ℝ → ℝ) (angle C : ℝ) (Y : ℝ) : ℝ :=
  ((fullBottomCount a κ scale mean angle Y : ℝ) * (blockStep a κ scale mean Y : ℝ) /
      (wordLength scale Y : ℝ)) * (1 - modelLoss scale mean angle Y) -
    maskLoss a κ scale mean angle C Y

/-- Paper: lem:coverage (Lemma F.18), the actual logarithmic real scale diverges.
-/
theorem logScaleTendsto (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) : Tendsto (logScale scale) atTop atTop :=
  Real.tendsto_log_atTop.comp hscale

/-- Paper: lem:coverage (Lemma F.18), the unchanged real mean diverges.
-/
theorem meanTendsto (scale mean : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) : Tendsto mean atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (hscale.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hmean] with Y hY
  exact hY.1

/-- Paper: lem:coverage (Lemma F.18), the actual Poisson height diverges.
-/
theorem cellHeightTendsto (scale mean : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) : Tendsto (cellHeight mean) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (meanTendsto scale mean hscale hmean))

/-- Paper: lem:coverage (Lemma F.18), the real cast of the Poisson height diverges.
-/
theorem cellHeightCastTendsto (scale mean : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) : Tendsto (fun Y => (cellHeight mean Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (cellHeightTendsto scale mean hscale hmean)

/-- Paper: lem:coverage (Lemma F.18), the literal tolerance diverges.
-/
theorem toleranceTendsto (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) : Tendsto (tolerance scale) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
      (logScaleTendsto scale hscale))

/-- Paper: lem:coverage (Lemma F.18), the prescribed integer dilation diverges.
-/
theorem dilationTendsto (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) : Tendsto (dilation scale) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (logScaleTendsto scale hscale)))

/-- Paper: lem:coverage (Lemma F.18), the actual rounded word length diverges.
-/
theorem wordLengthTendsto (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) : Tendsto (wordLength scale) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hscale)

/-- Paper: lem:coverage (Lemma F.18), logarithmic mass is negligible compared with the real scale.
-/
theorem logScaleDivScaleTendstoZero (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => logScale scale Y / scale Y) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, logScale] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hscale

/-- Paper: lem:coverage (Lemma F.18), the true integer pivot stays below the unchanged mean.
-/
theorem pivotLtMeanEventually (scale mean : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y)
    (b : ℝ → ℝ)
    (hb : ∀ᶠ Y : ℝ in atTop, b Y ≤ 6 * logScale scale Y) :
    ∀ᶠ Y : ℝ in atTop, b Y < mean Y := by
  have hsmall := (logScaleDivScaleTendstoZero scale hscale).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 24)
  filter_upwards [hsmall, hb, hmean, hscale.eventually_gt_atTop 0]
    with Y hnu hbY hm hlam
  have hn := (div_lt_iff₀ hlam).mp hnu
  nlinarith [hm.1]

/-- Paper: lem:coverage (Lemma F.18), the floor changes the square scale by a vanishing fraction.
-/
theorem wordLengthDivScaleSquareTendstoOne (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => (wordLength scale Y : ℝ) / scale Y ^ (2 : ℕ)) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hscale)

end LambertDigits.Foundations.Analytic.RealCoverage
