import LambertDigits.Pairs.FixedGap.CentralMassScale

/-! # The exact leading normalization of the true central mass -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the genuine Poisson mean
divided by log log u tends to one through every real scale. -/
theorem modelMeanNormalizedLimit :
    Tendsto (fun u : ℝ => modelMean u / LambertDigits.Correlation.Interface.lam u) atTop (𝓝 1) := by
  have hb : Tendsto (fun u : ℝ => 20*(log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u))
      atTop (𝓝 0) := by
    simpa only [mul_zero, LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda, LambertDigits.Correlation.Interface.lam] using
      LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.const_mul 20
  have hdom : ∀ᶠ u : ℝ in atTop,
      |modelMean u / LambertDigits.Correlation.Interface.lam u - 1| ≤ 20*(log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u) := by
    filter_upwards [modelMeanDeviationEventually, lambdaTendstoAtTop.eventually_gt_atTop 0]
      with u hu hlam
    have he : modelMean u / LambertDigits.Correlation.Interface.lam u - 1 =
        -(LambertDigits.Correlation.Interface.lam u-modelMean u)/LambertDigits.Correlation.Interface.lam u := by field_simp; ring
    rw [he, abs_div, abs_neg, abs_of_nonneg hu.1, abs_of_pos hlam]
    exact (div_le_div_of_nonneg_right hu.2.1 hlam.le).trans_eq (by ring)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall (fun u => abs_nonneg (modelMean u/LambertDigits.Correlation.Interface.lam u-1))) hdom hb

/-- Paper: cor:single-gap (Corollary 4.7), the actual Poisson mean
tends to infinity on all real scales. -/
theorem modelMeanTendstoAtTop : Tendsto modelMean atTop atTop := by
  apply tendsto_atTop_mono' atTop (modelMeanDeviationEventually.mono (fun _ h => h.2.2))
  exact lambdaTendstoAtTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)

/-- Paper: cor:single-gap (Corollary 4.7), the genuine central
Skellam mass has its exact leading normalization at its own mean. -/
theorem centralMassMeanNormalization :
    Tendsto (fun u : ℝ => 2*sqrt (Real.pi*modelMean u)*centralMass u) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := skellamLocalLaw
  have hc : Tendsto (fun u : ℝ => C/modelMean u) atTop (𝓝 0) :=
    modelMeanTendstoAtTop.const_div_atTop C
  have he : ∀ᶠ u : ℝ in atTop,
      |2*sqrt (Real.pi*modelMean u)*centralMass u-1| ≤ C/modelMean u := by
    filter_upwards [modelMeanTendstoAtTop.eventually_gt_atTop 0] with u hu
    exact (hbound (modelMean u) hu).1
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall (fun u => abs_nonneg (2*sqrt (Real.pi*modelMean u)*centralMass u-1))) he hc

/-- Paper: cor:single-gap (Corollary 4.7), the true leading
factor is exactly 2√(π log log u), on every real scale. -/
theorem centralMassNormalization :
    Tendsto (fun u : ℝ => 2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u)
      atTop (𝓝 1) := by
  have hr : Tendsto (fun u : ℝ => sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)) atTop (𝓝 1) := by
    have h := (modelMeanNormalizedLimit.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).sqrt
    simpa only [inv_div, inv_one, sqrt_one] using h
  have hh := hr.mul centralMassMeanNormalization
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [lambdaTendstoAtTop.eventually_gt_atTop 0,
    modelMeanTendstoAtTop.eventually_gt_atTop 0] with u hlam hmu
  have he : sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*sqrt (Real.pi*modelMean u) =
      sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u) := by
    rw [← sqrt_mul (div_nonneg hlam.le hmu.le)]
    congr 1
    field_simp
    <;> ring
  calc
    _ = 2*(sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*sqrt (Real.pi*modelMean u))*centralMass u := by ring
    _ = _ := by rw [he]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.centralMassNormalization
