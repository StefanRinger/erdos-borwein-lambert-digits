import LambertDigits.Pairs.FixedGap.MarkedComparison

/-! # Vanishing scale errors after the fixed mark cuts -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the actual full
period contributes a vanishing Q/u rounding error on all real scales. -/
theorem modelPeriodRatioTendsto :
    Tendsto (fun u : ℝ => (modelPeriod u : ℝ)/u) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    positivity
  · filter_upwards [modelPeriodEventuallyBounded (1/2) (by norm_num),
      eventually_gt_atTop (0 : ℝ)] with u hQ hu
    calc
      _ ≤ u^(1/2 : ℝ)/u := div_le_div_of_nonneg_right hQ hu.le
      _ = u^(-(1/2 : ℝ)) := by
        rw [show -(1/2 : ℝ) = 1/2-1 by norm_num, Real.rpow_sub hu, Real.rpow_one]

/-- Paper: app:proof-single-gap (Appendix C.2), every actual
scale-dependent term in the marked relative error tends to zero. -/
theorem markedScaleErrorTendsto (C : ℝ) :
    Tendsto (fun u : ℝ => C*relativeErrorRate u +
      (modelPeriod u : ℝ)/u + 14/LambertDigits.Correlation.Interface.lam u^5) atTop (𝓝 0) := by
  have htail : Tendsto (fun u : ℝ => 14/LambertDigits.Correlation.Interface.lam u^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp lambdaTendstoAtTop)
  simpa only [mul_zero, zero_add] using
    ((relativeErrorRateTendsto.const_mul C).add modelPeriodRatioTendsto).add htail

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.markedScaleErrorTendsto
