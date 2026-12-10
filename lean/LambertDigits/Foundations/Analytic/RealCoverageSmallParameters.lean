import LambertDigits.Foundations.Analytic.RealCoverageParameters

/-! Small logarithmic tolerances and exact Poisson cell heights, for real Y.
The elementary estimates are copied from AtomScales/GainFoundations and
adapted to free real scale and mean, with the wider upper comparison 2 lambda. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the actual tolerance is negligible relative to nu.
-/
theorem toleranceDivLogScaleTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => (tolerance scale Y : ℝ) / logScale scale Y) atTop (𝓝 0) := by
  have hnu := logScaleTendsto scale hscale
  have hp : Tendsto (fun Y => logScale scale Y ^ (9 / 10 : ℝ) / logScale scale Y)
      atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnu).congr'
    filter_upwards [hnu.eventually_gt_atTop 0] with Y hY
    simp only [Function.comp_apply]
    calc
      logScale scale Y ^ (-(1 / 10 : ℝ)) = logScale scale Y ^ ((9 / 10 : ℝ) - 1) := by norm_num
      _ = _ := by rw [Real.rpow_sub hY, Real.rpow_one]
  have hi : Tendsto (fun Y => 1 / logScale scale Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnu
  have hu : Tendsto (fun Y => (logScale scale Y ^ (9 / 10 : ℝ) + 1) / logScale scale Y)
      atTop (𝓝 0) := by simpa only [add_div, zero_add] using hp.add hi
  apply squeeze_zero'
  · filter_upwards [hnu.eventually_ge_atTop 0] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY
  · filter_upwards [hnu.eventually_gt_atTop 0] with Y hY
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hY.le (9 / 10 : ℝ))).le hY.le
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), logarithmic mass is negligible on the square-root scale.
-/
theorem logScaleDivSqrtScaleTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => logScale scale Y / Real.sqrt (scale Y)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow, logScale, Function.comp_def] using
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hscale

/-- Paper: lem:coverage (Lemma F.18), the true mean is controlled by its rounded cell height.
-/
theorem meanLeFourCellHeightSquareEventually (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, mean Y ≤ 4 * (cellHeight mean Y : ℝ)^2 := by
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 1,
    (meanTendsto scale mean hscale hmean).eventually_ge_atTop 0] with Y hH hm
  have hHr : (1 : ℝ) ≤ cellHeight mean Y := by exact_mod_cast hH
  have hf := Nat.lt_floor_add_one (Real.sqrt (mean Y))
  change Real.sqrt (mean Y) < (cellHeight mean Y : ℝ) + 1 at hf
  have hsqrt := Real.sq_sqrt hm
  have hsqrt0 := Real.sqrt_nonneg (mean Y)
  nlinarith [sq_nonneg ((cellHeight mean Y : ℝ) - 1)]

/-- Paper: lem:coverage (Lemma F.18), the actual large scale is bounded by the square of the height.
-/
theorem scaleLeEightCellHeightSquareEventually (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, scale Y ≤ 8 * (cellHeight mean Y : ℝ)^2 := by
  filter_upwards [hmean, meanLeFourCellHeightSquareEventually scale mean hscale hmean]
    with Y hm hH
  nlinarith [hm.1]

/-- Paper: lem:coverage (Lemma F.18), logarithmic mass is negligible relative to the actual height.
-/
theorem logScaleDivCellHeightTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => logScale scale Y / (cellHeight mean Y : ℝ)) atTop (𝓝 0) := by
  have hu := (logScaleDivSqrtScaleTendstoZero scale hscale).const_mul 4
  simp only [mul_zero] at hu
  apply squeeze_zero' (g := fun Y => 4 * (logScale scale Y / Real.sqrt (scale Y)))
  · filter_upwards [(logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hY
    exact div_nonneg hY (Nat.cast_nonneg _)
  · filter_upwards [scaleLeEightCellHeightSquareEventually scale mean hscale hmean,
      hscale.eventually_gt_atTop 0,
      (logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hH hs hnu
    have hsqrt : 0 < Real.sqrt (scale Y) := Real.sqrt_pos.mpr hs
    have hhigh : Real.sqrt (scale Y) ≤ 4 * (cellHeight mean Y : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg (cellHeight mean Y : ℝ)]⟩
    calc
      _ ≤ logScale scale Y / (Real.sqrt (scale Y) / 4) :=
        div_le_div_of_nonneg_left hnu (by positivity) (by linarith)
      _ = _ := by ring
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), the literal tolerance is negligible in an actual cell.
-/
theorem toleranceDivCellHeightTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (tolerance scale Y : ℝ) / (cellHeight mean Y : ℝ)) atTop (𝓝 0) := by
  have h := (toleranceDivLogScaleTendstoZero scale hscale).mul
    (logScaleDivCellHeightTendstoZero scale mean hscale hmean)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(logScaleTendsto scale hscale).eventually_gt_atTop 0] with Y hnu
  field_simp

/-- Paper: lem:coverage (Lemma F.18), the actual tolerance leaves the required eighth-cell reserve.
-/
theorem toleranceLeCellHeightDivEightEventually (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, (tolerance scale Y : ℝ) ≤ (cellHeight mean Y : ℝ) / 8 := by
  filter_upwards [(toleranceDivCellHeightTendstoZero scale mean hscale hmean).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 8),
    (cellHeightCastTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y hY hH
  have hh := (div_le_iff₀ hH).mp hY
  linarith

/-- Paper: lem:coverage (Lemma F.18), logarithmic cell height is bounded by the actual nu.
-/
theorem logCellHeightLeLogScaleEventually (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, Real.log (cellHeight mean Y : ℝ) ≤ logScale scale Y := by
  filter_upwards [hmean, hscale.eventually_gt_atTop 0,
    (cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
    (meanTendsto scale mean hscale hmean).eventually_ge_atTop 0,
    (logScaleTendsto scale hscale).eventually_ge_atTop (Real.log 2)] with Y hm hs hH hm0 hnu
  have hHr : (0 : ℝ) < cellHeight mean Y := Nat.cast_pos.mpr hH
  have hbound : (cellHeight mean Y : ℝ)^2 ≤ 2 * scale Y :=
    (poissonCellHeight_sq_le hm0).trans hm.2
  have hlog := Real.log_le_log (pow_pos hHr 2) hbound
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs.ne'] at hlog
  change 2 * Real.log (cellHeight mean Y : ℝ) ≤ Real.log 2 + logScale scale Y at hlog
  linarith

end LambertDigits.Foundations.Analytic.RealCoverage
