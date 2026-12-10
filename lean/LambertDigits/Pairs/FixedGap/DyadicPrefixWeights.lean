import LambertDigits.Pairs.FixedGap.CentralNormalization
import LambertDigits.Pairs.FixedGap.DyadicPrefixBounded
import LambertDigits.Correlation.Natural.Prefix

/-! # The literal slowly varying normalization on half scales -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the exact displayed leading normalization. -/
def prefixWeight (x : ℝ) : ℝ := 2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)

/-- Paper: cor:single-gap (Corollary 4.7), the literal normalization is nonnegative. -/
theorem prefixWeightNonneg (x : ℝ) : 0 ≤ prefixWeight x := by unfold prefixWeight; positivity

/-- Paper: cor:single-gap (Corollary 4.7), the literal normalization tends to infinity. -/
theorem prefixWeightTendstoAtTop : Tendsto prefixWeight atTop atTop := by
  have h := (Real.tendsto_sqrt_atTop.comp
    (lambdaTendstoAtTop.const_mul_atTop Real.pi_pos)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  change Tendsto (fun x : ℝ => 2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)) atTop atTop
  simpa only [Function.comp_apply] using h

/-- Paper: cor:single-gap (Corollary 4.7), the logarithmic half-scale ratio tends to one. -/
theorem logHalfRatioTendsto :
    Tendsto (fun x : ℝ => log (x/2)/log x) atTop (𝓝 1) := by
  have hz : Tendsto (fun x : ℝ => log 2/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := hz.const_sub 1
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.log_div (by linarith : x ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [(log_pos hx).ne']

/-- Paper: cor:single-gap (Corollary 4.7), the actual log-log values differ by a vanishing amount. -/
theorem lambdaHalfDifferenceTendsto :
    Tendsto (fun x : ℝ => LambertDigits.Correlation.Interface.lam (x/2)-LambertDigits.Correlation.Interface.lam x) atTop (𝓝 0) := by
  have h := logHalfRatioTendsto.log (by norm_num : (1 : ℝ) ≠ 0)
  simp only [log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  rw [Real.log_div (log_pos (by linarith : 1 < x/2)).ne'
    (log_pos (by linarith : 1 < x)).ne']
  rfl

/-- Paper: cor:single-gap (Corollary 4.7), the absolute normalization change across a half scale tends to zero. -/
theorem prefixWeightHalfDifferenceTendsto :
    Tendsto (fun x : ℝ => prefixWeight x-prefixWeight (x/2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hsqrt : Tendsto (fun x : ℝ => sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (lambdaTendstoAtTop.const_mul_atTop Real.pi_pos)
  have hden : Tendsto (fun x : ℝ =>
      sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)+sqrt (Real.pi*LambertDigits.Correlation.Interface.lam (x/2))) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hsqrt
    exact Eventually.of_forall (fun x => le_add_of_nonneg_right (sqrt_nonneg _))
  have hnum := lambdaHalfDifferenceTendsto.neg.const_mul (2*Real.pi)
  simp only [neg_zero, mul_zero] at hnum
  have hquot := hnum.div_atTop hden
  apply hquot.congr'
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0,
    (lambdaTendstoAtTop.comp hh).eventually_gt_atTop 0] with x hx hy
  have hax : 0 < Real.pi*LambertDigits.Correlation.Interface.lam x := mul_pos Real.pi_pos hx
  have hay : 0 < Real.pi*LambertDigits.Correlation.Interface.lam (x/2) := mul_pos Real.pi_pos hy
  have hsum : sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)+sqrt (Real.pi*LambertDigits.Correlation.Interface.lam (x/2)) ≠ 0 :=
    (add_pos (sqrt_pos.mpr hax) (sqrt_pos.mpr hay)).ne'
  dsimp only [prefixWeight]
  field_simp [hsum]
  nlinarith [sq_sqrt hax.le, sq_sqrt hay.le]

/-- Paper: cor:single-gap (Corollary 4.7), the exact normalization ratio across a half scale tends to one. -/
theorem prefixWeightHalfRatioTendsto :
    Tendsto (fun x : ℝ => prefixWeight x/prefixWeight (x/2)) atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hden := prefixWeightTendstoAtTop.comp hh
  have hz := prefixWeightHalfDifferenceTendsto.div_atTop hden
  have h := hz.const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [hden.eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_apply] at hx ⊢
  field_simp [hx.ne']
  ring

/-- Paper: cor:single-gap (Corollary 4.7), the actual normalization is monotone above 1. -/
theorem prefixWeightMono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    prefixWeight x ≤ prefixWeight y := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact log_le_log (log_pos hx) (log_le_log (by linarith) hxy)

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightTendstoAtTop
#print axioms LambertDigits.Pairs.FixedGap.logHalfRatioTendsto
#print axioms LambertDigits.Pairs.FixedGap.lambdaHalfDifferenceTendsto
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightHalfDifferenceTendsto
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightHalfRatioTendsto
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightMono
