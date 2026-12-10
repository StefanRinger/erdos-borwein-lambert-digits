import LambertDigits.Foundations.Analytic.RealActiveReadWindow

/-! Literal elementary the corresponding statement orders for an arbitrary real divergent scale.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: par:orders, the exact logarithmic floor error tends to zero.
-/
theorem logDilationErrorTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => log (dilation scale Y : ℝ) - sqrt (logScale scale Y))
      atTop (𝓝 0) := by
  have he := tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (logScaleTendsto scale hscale))
  have hf := tendsto_nat_floor_div_atTop.comp he
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hf
  simp only [log_one] at hl
  apply hl.congr'
  filter_upwards [] with Y
  have hd : (dilation scale Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dilationPos scale Y).ne'
  change log ((dilation scale Y : ℝ) / exp (sqrt (logScale scale Y))) = _
  rw [log_div hd (exp_ne_zero _), log_exp]

/-- Paper: par:orders, the actual half-open dilation set has at least D/2 elements.
-/
theorem dilationHalfCardLower (D : ℕ) :
    (D : ℝ) / 2 ≤ ((LambertDigits.Foundations.Entropy.dilations D).card : ℝ) := by
  rw [LambertDigits.Foundations.Entropy.dilations_card]
  have h : D ≤ 2 * (D - D / 2) := by omega
  have hh : (D : ℝ) ≤ 2 * ((D - D / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- Paper: par:orders, the exact padding ceiling is uniformly linear in lambda.
-/
theorem paddingLeScaleEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, (⌈Cpad * scale Y⌉₊ : ℝ) ≤ (Cpad + 1) * scale Y := by
  filter_upwards [hscale.eventually_ge_atTop 1] with Y hs
  have hc := Nat.ceil_lt_add_one (mul_nonneg hCpad (by linarith : 0 ≤ scale Y))
  nlinarith

/-- Paper: par:orders, the literal padding is o(the rounded word length).
-/
theorem paddingDivWordLengthTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    Tendsto (fun Y => (⌈Cpad * scale Y⌉₊ : ℝ) / (wordLength scale Y : ℝ))
      atTop (𝓝 0) := by
  have hmajor := (scaleDivWordLengthTendstoZero scale hscale).const_mul (Cpad + 1)
  simp only [mul_zero] at hmajor
  apply squeeze_zero' (Eventually.of_forall fun Y => by positivity) _ hmajor
  filter_upwards [paddingLeScaleEventually scale hscale hCpad] with Y hY
  have h := div_le_div_of_nonneg_right hY (Nat.cast_nonneg (wordLength scale Y))
  simpa only [mul_div_assoc] using h

/-- Paper: par:orders, the same floor(exp(sqrt(log lambda))) is at most lambda/4.
-/
theorem dilationLeQuarterScaleEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop, (dilation scale Y : ℝ) ≤ scale Y / 4 := by
  filter_upwards [hscale.eventually_gt_atTop 0,
    (logScaleTendsto scale hscale).eventually_ge_atTop 16] with Y hs hnu
  have h := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda
    (Y := exp (exp (scale Y))) (by simpa [LambertDigits.Arithmetic.Model.PaperParameter.lambda] using hs)
    (by simpa [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda, logScale] using hnu)
  simpa [LambertDigits.Arithmetic.Model.PaperParameter.D, LambertDigits.Arithmetic.Model.PaperParameter.nu,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda, dilation, logScale] using h

/-- Paper: par:orders, both literal read-cardinality bounds,
with the unchanged cubic scale and unchanged constant four.
-/
theorem frameReadCardBoundsEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop,
      ((dilation scale Y * (readLength scale Cpad Y + 1) + 1 : ℕ) : ℝ) ≤
        scale Y ^ (3 : ℕ) ∧
      ((dilation scale Y * (readLength scale Cpad Y + 1) + 1 : ℕ) : ℝ) /
        (((LambertDigits.Foundations.Entropy.dilations (dilation scale Y)).card : ℝ) * wordLength scale Y) ≤ 4 := by
  filter_upwards [dilationLeQuarterScaleEventually scale hscale,
    readLengthLeTwoScaleSquareEventually scale hscale hCpad,
    (paddingDivWordLengthTendstoZero scale hscale hCpad).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    (wordLengthTendsto scale hscale).eventually_ge_atTop 4,
    hscale.eventually_ge_atTop 2] with Y hD hL hH hEll hs
  have hdpos : (0 : ℝ) < dilation scale Y := by exact_mod_cast dilationPos scale Y
  have hd1 : (1 : ℝ) ≤ dilation scale Y := by exact_mod_cast dilationPos scale Y
  have hell : (4 : ℝ) ≤ wordLength scale Y := by exact_mod_cast hEll
  have hm := dilationHalfCardLower (dilation scale Y)
  have hmpos : (0 : ℝ) < (LambertDigits.Foundations.Entropy.dilations (dilation scale Y)).card := by linarith
  have hbound := mul_le_mul hD hL (by positivity) (by linarith : 0 ≤ scale Y / 4)
  have hpad : (⌈Cpad * scale Y⌉₊ : ℝ) + 2 ≤ wordLength scale Y := by
    have hh := (div_le_iff₀ (by linarith : (0 : ℝ) < wordLength scale Y)).mp hH
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpad hdpos.le
  have hm' := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (wordLength scale Y : ℝ))
  constructor
  · push_cast
    nlinarith [pow_nonneg (by linarith : 0 ≤ scale Y) 3]
  · apply (div_le_iff₀ (mul_pos hmpos (by linarith))).mpr
    simp only [readLength, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at *
    nlinarith

end LambertDigits.Foundations.Analytic.RealCoverage
