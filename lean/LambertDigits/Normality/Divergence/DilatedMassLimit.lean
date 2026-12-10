import LambertDigits.Normality.Divergence.ActiveScaleComparison

/-! The literal active-mass comparison on the growing actual source interval. -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Normality.Divergence.MStarDataDiv
variable {a : ℕ}

/-- Paper: par:orders, the logarithm of the actual growing
    dilation is negligible against the logarithm of every output scale.
-/
theorem log_dilation_ratio_tendsto_zero (d : MStarDataDiv a) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y : ℝ => Real.log (c * (d.activeDilation Y : ℝ)) / Real.log Y)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ =>
      (Real.log (2*c) + Real.log (Real.log Y)) / Real.log Y) atTop (𝓝 0) := by
    have h := (Real.tendsto_log_atTop.const_div_atTop (Real.log (2*c))).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop)
    simpa only [zero_add, add_div, Function.comp_apply, id_eq] using h
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    have hD : (1 : ℝ) ≤ d.activeDilation Y := by exact_mod_cast d.activeDilation_pos Y
    have hprod : 1 ≤ c * (d.activeDilation Y : ℝ) := by nlinarith
    exact div_nonneg (Real.log_nonneg hprod) (Real.log_pos hY).le
  · filter_upwards [d.eventually_activeDilation_le_scale,
      d.eventually_activeScale_le_two_log_log, eventually_gt_atTop (1 : ℝ)]
      with Y hD hA hY
    have hc0 : 0 < c := zero_lt_one.trans_le hc
    have hDp : (0 : ℝ) < d.activeDilation Y := by exact_mod_cast d.activeDilation_pos Y
    have hlogY := Real.log_pos hY
    have hDLog : (d.activeDilation Y : ℝ) ≤ 2 * Real.log Y := by
      have hh := Real.log_le_self hlogY.le
      linarith
    have hh := Real.log_le_log (mul_pos hc0 hDp)
      (mul_le_mul_of_nonneg_left hDLog hc0.le)
    have he : c * (2 * Real.log Y) = (2*c) * Real.log Y := by ring
    rw [he, Real.log_mul (by positivity : 2*c ≠ 0) hlogY.ne'] at hh
    exact div_le_div_of_nonneg_right hh hlogY.le

/-- Paper: par:orders, the actual sample N(Y)=D(Y)Y
    has logarithmic ratio one on every scale.
-/
theorem log_sample_ratio_tendsto_one (d : MStarDataDiv a) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y : ℝ => Real.log (c * d.activeSampleSize Y) / Real.log Y)
      atTop (𝓝 1) := by
  have h := (d.log_dilation_ratio_tendsto_zero hc).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hDp : (0 : ℝ) < d.activeDilation Y := by exact_mod_cast d.activeDilation_pos Y
  have hY0 : 0 < Y := zero_lt_one.trans hY
  rw [d.activeSampleSize_eq, ← mul_assoc, Real.log_mul (mul_pos hc0 hDp).ne' hY0.ne']
  rw [add_div, div_self (Real.log_pos hY).ne']

/-- Paper: par:orders, the full prime reciprocal mass
    on the true growing source window tends to zero.
-/
theorem dilatedPrimeWindow_tendsto_zero (d : MStarDataDiv a) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y : ℝ => LambertDigits.Arithmetic.Model.primeWindow Y (c * d.activeSampleSize Y))
      atTop (𝓝 0) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hlog : Tendsto (fun Y : ℝ => Real.log (Real.log (c * d.activeSampleSize Y)) -
      Real.log (Real.log Y)) atTop (𝓝 0) := by
    have h := (d.log_sample_ratio_tendsto_one hc).log one_ne_zero
    simp only [Real.log_one] at h
    apply h.congr'
    filter_upwards [d.eventually_dilated_sample_bounds c hc,
      eventually_gt_atTop (1 : ℝ)] with Y hN hY
    exact Real.log_div (Real.log_pos (hY.trans_le hN.1)).ne' (Real.log_pos hY).ne'
  have hM := LambertDigits.Arithmetic.Model.mertens_window_tendsto (fun Y : ℝ => Y)
    (fun Y : ℝ => c * d.activeSampleSize Y) tendsto_id
    (d.activeSampleSize_tendsto.const_mul_atTop hc0)
    ((d.eventually_dilated_sample_bounds c hc).mono (fun _ h => h.1))
  simpa only [sub_add_cancel, add_zero] using hM.add hlog

/-- Paper: par:orders, the literal A(cN(Y))=A(Y)+o(1)
    with the actual divergent active scale and its growing dilation.
-/
theorem activeScale_dilated_difference_tendsto_zero (d : MStarDataDiv a)
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y : ℝ => d.activeScale (c * d.activeSampleSize Y) - d.activeScale Y)
      atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (d.dilatedPrimeWindow_tendsto_zero hc)
  · filter_upwards [d.eventually_dilated_sample_bounds c hc,
      eventually_ge_atTop (0 : ℝ)] with Y hN hY
    exact (activeMass_sub_bounds d.P₀ hY hN.1).1
  · filter_upwards [d.eventually_dilated_sample_bounds c hc,
      eventually_ge_atTop (0 : ℝ)] with Y hN hY
    exact (activeMass_sub_bounds d.P₀ hY hN.1).2

/-- Paper: par:orders, the same literal comparison on
    every natural scale with the exact integer sample size.
-/
theorem activeScale_dilated_nat_difference_tendsto_zero (d : MStarDataDiv a)
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y : ℕ => d.activeScale (c * (d.activeSampleSizeNat Y : ℝ)) -
      d.activeScale (Y : ℝ)) atTop (𝓝 0) := by
  simpa only [activeSampleSizeNat_cast, Function.comp_def] using
    (d.activeScale_dilated_difference_tendsto_zero hc).comp tendsto_natCast_atTop_atTop

end LambertDigits.Normality.Divergence.MStarDataDiv
