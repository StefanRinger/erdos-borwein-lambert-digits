import LambertDigits.Foundations.Analytic.RealCoverageSmallParameters

/-! Literal Euler-product bounds on the unchanged real parameter.
Only the elementary numerical part of RoughnessScales is copied. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the actual dilation is positive at every real scale.
-/
theorem dilationPos (scale : ℝ → ℝ) (Y : ℝ) : 0 < dilation scale Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)

/-- Paper: lem:coverage (Lemma F.18), the actual roughness Euler product is positive.
-/
theorem roughnessPos (scale : ℝ → ℝ) (Y : ℝ) : 0 < roughness scale Y :=
  PrimeGapNormality.Prime.eulerProdNat_pos (dilation scale Y)

/-- Paper: lem:coverage (Lemma F.18), the actual roughness product is at most one.
-/
theorem roughnessLeOne (scale : ℝ → ℝ) (Y : ℝ) : roughness scale Y ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    exact (PrimeGapNormality.Prime.one_sub_inv_pos (Nat.prime_of_mem_primesLE hp)).le
  · intro p hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith

/-- Paper: lem:coverage (Lemma F.18), the literal floor gives the exact upper logarithmic bound.
-/
theorem logDilationUpper (scale : ℝ → ℝ) (Y : ℝ) :
    Real.log (dilation scale Y : ℝ) ≤ Real.sqrt (logScale scale Y) := by
  have hf : (dilation scale Y : ℝ) ≤ Real.exp (Real.sqrt (logScale scale Y)) :=
    Nat.floor_le (Real.exp_pos _).le
  have h := Real.log_le_log (Nat.cast_pos.mpr (dilationPos scale Y)) hf
  simpa only [Real.log_exp] using h

/-- Paper: lem:coverage (Lemma F.18), the literal dilation loses at most half its logarithm.
-/
theorem logDilationLowerEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop,
      Real.sqrt (logScale scale Y) / 2 ≤ Real.log (dilation scale Y : ℝ) :=
  LambertDigits.Foundations.Analytic.logFloorExpSqrtEventually (logScale scale) (logScaleTendsto scale hscale)

/-- Paper: lem:coverage (Lemma F.18), two-sided bounds for the actual Euler product.
-/
theorem roughnessBoundsEventually (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (-30) / Real.sqrt (logScale scale Y) ≤ roughness scale Y ∧
      roughness scale Y ≤ 2 / Real.sqrt (logScale scale Y) := by
  filter_upwards [(dilationTendsto scale hscale).eventually_ge_atTop 16,
    (logScaleTendsto scale hscale).eventually_gt_atTop 0,
    logDilationLowerEventually scale hscale] with Y hD hnu hloglo
  have hDr : (16 : ℝ) ≤ dilation scale Y := by exact_mod_cast hD
  have hm := PrimeGapNormality.Prime.eulerProd_two_sided hDr
  rw [PrimeGapNormality.Prime.eulerProd_coe_nat] at hm
  change Real.exp (-30) / Real.log (dilation scale Y : ℝ) ≤ roughness scale Y ∧
    roughness scale Y ≤ 1 / Real.log (dilation scale Y : ℝ) at hm
  have hlogD : 0 < Real.log (dilation scale Y : ℝ) := Real.log_pos (by linarith)
  have hsqrt := Real.sqrt_pos.mpr hnu
  refine ⟨(div_le_div_of_nonneg_left (Real.exp_pos _).le hlogD
    (logDilationUpper scale Y)).trans hm.1, ?_⟩
  exact hm.2.trans (by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (half_pos hsqrt) hloglo
    convert hh using 1 <;> ring)

/-- Paper: lem:coverage (Lemma F.18), expected retained tolerance tends to infinity.
-/
theorem roughnessMulToleranceTendsto (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => roughness scale Y * (tolerance scale Y : ℝ)) atTop atTop := by
  have hlow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (logScaleTendsto scale hscale)).const_mul_atTop (Real.exp_pos (-30))
  apply tendsto_atTop_mono' atTop _ hlow
  filter_upwards [roughnessBoundsEventually scale hscale,
    (logScaleTendsto scale hscale).eventually_gt_atTop 0] with Y hr hnu
  have hL : logScale scale Y ^ (9 / 10 : ℝ) ≤ (tolerance scale Y : ℝ) := Nat.le_ceil _
  have hh := mul_le_mul hr.1 hL (Real.rpow_nonneg hnu.le _) (roughnessPos scale Y).le
  have he : Real.exp (-30) / Real.sqrt (logScale scale Y) *
      logScale scale Y ^ (9 / 10 : ℝ) = Real.exp (-30) * logScale scale Y ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = Real.exp (-30) * (logScale scale Y ^ (9 / 10 : ℝ) /
          logScale scale Y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hnu]; norm_num
  simpa only [Function.comp_apply, he] using hh

/-- Paper: lem:coverage (Lemma F.18), expected retained cell size tends to infinity.
-/
theorem roughnessMulCellHeightTendsto (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => roughness scale Y * (cellHeight mean Y : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (roughnessMulToleranceTendsto scale hscale)
  filter_upwards [toleranceLeCellHeightDivEightEventually scale mean hscale hmean] with Y hL
  apply mul_le_mul_of_nonneg_left _ (roughnessPos scale Y).le
  have hh : (0 : ℝ) ≤ cellHeight mean Y := by positivity
  linarith

/-- Paper: lem:coverage (Lemma F.18), the actual inverse reserve scale vanishes.
-/
theorem inverseReserveScaleTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => 1 / (roughness scale Y * (cellHeight mean Y : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (roughnessMulCellHeightTendsto scale mean hscale hmean)

/-- Paper: lem:coverage (Lemma F.18), the literal Poisson no-hit bound tends to zero.
-/
theorem noHitScaleTendstoZero (scale : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y => Real.exp (-c * (roughness scale Y * (tolerance scale Y : ℝ))))
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((roughnessMulToleranceTendsto scale hscale).const_mul_atTop hc)

/-- Paper: lem:coverage (Lemma F.18), the exact positive retained-card reserve.
-/
theorem reserveThresholdPos (scale mean : ℝ → ℝ) {angle Y : ℝ}
    (hangle : 0 < angle) (hH : 0 < cellHeight mean Y) :
    0 < reserveThreshold scale mean angle Y :=
  mul_pos (mul_pos (paperReserveConstant_pos hangle) (roughnessPos scale Y))
    (Nat.cast_pos.mpr hH)

end LambertDigits.Foundations.Analytic.RealCoverage
