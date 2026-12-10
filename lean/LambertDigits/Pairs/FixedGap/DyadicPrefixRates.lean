import LambertDigits.Pairs.FixedGap.DyadicPrefix
import LambertDigits.Pairs.FixedGap.MismatchTail

/-! # The actual relative error rate on neighboring dyadic scales -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the actual lambda half-scale ratio tends to one. -/
theorem lambdaHalfRatioTendsto :
    Tendsto (fun x : ℝ => LambertDigits.Correlation.Interface.lam (x/2)/LambertDigits.Correlation.Interface.lam x) atTop (𝓝 1) := by
  have hz := lambdaHalfDifferenceTendsto.div_atTop lambdaTendstoAtTop
  have h := hz.const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0] with x hx
  field_simp [hx.ne']
  ring

/-- Paper: cor:single-gap (Corollary 4.7), the actual nu half-scale ratio tends to one. -/
theorem logLambdaHalfRatioTendsto :
    Tendsto (fun x : ℝ => log (LambertDigits.Correlation.Interface.lam (x/2))/log (LambertDigits.Correlation.Interface.lam x))
      atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hlog := lambdaHalfRatioTendsto.log (by norm_num : (1 : ℝ) ≠ 0)
  simp only [log_one] at hlog
  have hdiff : Tendsto (fun x : ℝ => log (LambertDigits.Correlation.Interface.lam (x/2))-log (LambertDigits.Correlation.Interface.lam x))
      atTop (𝓝 0) := by
    apply hlog.congr'
    filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0,
      (lambdaTendstoAtTop.comp hh).eventually_gt_atTop 0] with x hx hy
    exact log_div hy.ne' hx.ne'
  have hnu : Tendsto (fun x : ℝ => log (LambertDigits.Correlation.Interface.lam x)) atTop atTop :=
    Real.tendsto_log_atTop.comp lambdaTendstoAtTop
  have hz := hdiff.div_atTop hnu
  have h := hz.const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [hnu.eventually_gt_atTop 0] with x hx
  field_simp [hx.ne']
  ring

/-- Paper: cor:single-gap (Corollary 4.7), positivity of the actual relative error rate above lambda=1. -/
theorem relativeErrorRatePos {x : ℝ} (hx : 1 < LambertDigits.Correlation.Interface.lam x) :
    0 < relativeErrorRate x := by
  unfold relativeErrorRate
  exact mul_pos (sq_pos_of_pos (log_pos hx))
    (rpow_pos_of_pos (by linarith : 0 < LambertDigits.Correlation.Interface.lam x) _)

/-- Paper: cor:single-gap (Corollary 4.7), the literal relative error rate has half-scale ratio tending to one. -/
theorem relativeErrorRateHalfRatioTendsto :
    Tendsto (fun x : ℝ => relativeErrorRate (x/2)/relativeErrorRate x) atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hp := lambdaHalfRatioTendsto.rpow_const (p := -(1/4 : ℝ))
    (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have h := (logLambdaHalfRatioTendsto.pow 2).mul hp
  simp only [one_pow, one_rpow, mul_one] at h
  apply h.congr'
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0,
    (lambdaTendstoAtTop.comp hh).eventually_gt_atTop 0] with x hx hy
  dsimp only [Function.comp_apply] at hy
  rw [div_pow, Real.div_rpow hy.le hx.le]
  exact div_mul_div_comm _ _ _ _

/-- Paper: cor:single-gap (Corollary 4.7), the normalizing root times the required error rate still diverges. -/
theorem rootTimesRateTendstoAtTop :
    Tendsto (fun x : ℝ => sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)*relativeErrorRate x)
      atTop atTop := by
  have hlow : Tendsto (fun x : ℝ => sqrt Real.pi*(LambertDigits.Correlation.Interface.lam x)^(1/4 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp lambdaTendstoAtTop).const_mul_atTop
      (sqrt_pos.mpr Real.pi_pos)
  apply tendsto_atTop_mono' atTop _ hlow
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp lambdaTendstoAtTop).eventually_ge_atTop 1]
      with x hx hnu
  dsimp only [Function.comp_apply] at hnu
  have he : sqrt (LambertDigits.Correlation.Interface.lam x)*(LambertDigits.Correlation.Interface.lam x)^(-(1/4 : ℝ)) =
      (LambertDigits.Correlation.Interface.lam x)^(1/4 : ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hid : sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)*relativeErrorRate x =
      sqrt Real.pi*((log (LambertDigits.Correlation.Interface.lam x))^2*(LambertDigits.Correlation.Interface.lam x)^(1/4 : ℝ)) := by
    rw [sqrt_mul Real.pi_pos.le]
    unfold relativeErrorRate
    calc
      _ = sqrt Real.pi*((log (LambertDigits.Correlation.Interface.lam x))^2*
          (sqrt (LambertDigits.Correlation.Interface.lam x)*(LambertDigits.Correlation.Interface.lam x)^(-(1/4 : ℝ)))) := by ring
      _ = _ := by rw [he]
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have hsq : 1 ≤ (log (LambertDigits.Correlation.Interface.lam x))^2 := by nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (rpow_nonneg hx.le (1/4))

/-- Paper: cor:single-gap (Corollary 4.7), the absolute normalization change is negligible even relative to the required rate. -/
theorem prefixWeightHalfDifferenceDivRateTendsto :
    Tendsto (fun x : ℝ => (prefixWeight x-prefixWeight (x/2))/relativeErrorRate x)
      atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hden : Tendsto (fun x : ℝ =>
      (sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)+sqrt (Real.pi*LambertDigits.Correlation.Interface.lam (x/2)))*
        relativeErrorRate x) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ rootTimesRateTendstoAtTop
    filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 1] with x hx
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sqrt_nonneg _)) (relativeErrorRatePos hx).le
  have hnum := lambdaHalfDifferenceTendsto.neg.const_mul (2*Real.pi)
  simp only [neg_zero, mul_zero] at hnum
  apply (hnum.div_atTop hden).congr'
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 1,
    (lambdaTendstoAtTop.comp hh).eventually_gt_atTop 0] with x hx hy
  have hax : 0 < Real.pi*LambertDigits.Correlation.Interface.lam x := mul_pos Real.pi_pos (by linarith)
  have hay : 0 < Real.pi*LambertDigits.Correlation.Interface.lam (x/2) := mul_pos Real.pi_pos hy
  have hsum : sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)+sqrt (Real.pi*LambertDigits.Correlation.Interface.lam (x/2)) ≠ 0 :=
    (add_pos (sqrt_pos.mpr hax) (sqrt_pos.mpr hay)).ne'
  have hr := (relativeErrorRatePos hx).ne'
  dsimp only [prefixWeight]
  field_simp [hsum, hr]
  nlinarith [sq_sqrt hax.le, sq_sqrt hay.le]

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.lambdaHalfRatioTendsto
#print axioms LambertDigits.Pairs.FixedGap.logLambdaHalfRatioTendsto
#print axioms LambertDigits.Pairs.FixedGap.relativeErrorRatePos
#print axioms LambertDigits.Pairs.FixedGap.relativeErrorRateHalfRatioTendsto
#print axioms LambertDigits.Pairs.FixedGap.rootTimesRateTendstoAtTop
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightHalfDifferenceDivRateTendsto
