import LambertDigits.Foundations.Analytic.RealActiveCoverageParameters

/-! The literal real active truncation L + ceil(Cpad lambda) and its
physical read window. No real sample size or output scale is rounded. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

def readLength (scale : ℝ → ℝ) (Cpad : ℝ) (Y : ℝ) : ℕ :=
  wordLength scale Y + ⌈Cpad * scale Y⌉₊

/-- Paper: lem:coverage (Lemma F.18), the actual truncation contains the retained word.
-/
theorem wordLengthLeReadLength (scale : ℝ → ℝ) (Cpad Y : ℝ) :
    wordLength scale Y ≤ readLength scale Cpad Y := Nat.le_add_right _ _

/-- Paper: lem:coverage (Lemma F.18), the true rounded read length remains quadratic in lambda.
-/
theorem readLengthLeTwoScaleSquareEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop,
      (readLength scale Cpad Y : ℝ) + 1 ≤ 2 * scale Y ^ (2 : ℕ) := by
  filter_upwards [hscale.eventually_ge_atTop (Cpad + 2), hscale.eventually_ge_atTop 1]
    with Y hC hs
  have hs0 : 0 ≤ scale Y := by linarith
  have hf : (wordLength scale Y : ℝ) ≤ scale Y ^ (2 : ℕ) := Nat.floor_le (sq_nonneg _)
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hCpad hs0)).le
  simp only [readLength, Nat.cast_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) hs0]

/-- Paper: lem:coverage (Lemma F.18), the true active scale is bounded by the sample logarithm.
-/
theorem activeScaleLeTwoLogSampleEventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, d.activeScale Y ≤ 2 * Real.log (d.activeSampleSize Y) := by
  filter_upwards [d.eventually_activeScale_le_two_log_log, eventually_gt_atTop (1 : ℝ)]
    with Y hA hY
  have hNY : Y ≤ d.activeSampleSize Y :=
    LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < Y) hNY
  have hloglog := Real.log_le_sub_one_of_pos (Real.log_pos hY)
  linarith

/-- Paper: lem:coverage (Lemma F.18), the actual cubic read scale is negligible relative to sqrt(N).
-/
theorem activeScaleCubeDivSqrtSampleTendstoZero {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ => d.activeScale Y ^ (3 : ℕ) / Real.sqrt (d.activeSampleSize Y))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun Y : ℝ => Real.log (d.activeSampleSize Y) ^ (3 : ℕ) /
      Real.sqrt (d.activeSampleSize Y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℕ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp d.activeSampleSize_tendsto
  have hu := hbase.const_mul 8
  simp only [mul_zero] at hu
  apply squeeze_zero' (g := fun Y : ℝ =>
    8 * (Real.log (d.activeSampleSize Y) ^ (3 : ℕ) / Real.sqrt (d.activeSampleSize Y)))
  · exact Eventually.of_forall (fun Y => div_nonneg (pow_nonneg (d.activeScale_pos Y).le _)
      (Real.sqrt_nonneg _))
  · filter_upwards [activeScaleLeTwoLogSampleEventually d] with Y hY
    have hp := pow_le_pow_left₀ (d.activeScale_pos Y).le hY 3
    have hh := div_le_div_of_nonneg_right hp (Real.sqrt_nonneg (d.activeSampleSize Y))
    simpa only [mul_pow, show (2 : ℝ)^3 = 8 by norm_num, mul_div_assoc] using hh
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), every physical read offset lies in the literal sqrt(N) window.
-/
theorem activeReadWindowEventually {a : ℕ} (d : MStarDataDiv a) {Cpad : ℝ}
    (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop,
      ((d.activeDilation Y * (readLength d.activeScale Cpad Y + 1) : ℕ) : ℝ) ≤
        Real.sqrt (d.activeSampleSize Y) := by
  have hsmall := (activeScaleCubeDivSqrtSampleTendstoZero d).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hsmall, d.eventually_activeDilation_le_scale,
    readLengthLeTwoScaleSquareEventually d.activeScale d.activeScale_tendsto hCpad,
    d.activeSampleSize_tendsto.eventually_gt_atTop 0] with Y hsmallY hD hJ hN
  have hsqrt := Real.sqrt_pos.mpr hN
  have hcube := (div_le_iff₀ hsqrt).mp hsmallY
  have hmul := mul_le_mul hD hJ
    (by positivity : 0 ≤ (readLength d.activeScale Cpad Y : ℝ) + 1) (d.activeScale_pos Y).le
  push_cast
  nlinarith

end LambertDigits.Foundations.Analytic.RealCoverage
