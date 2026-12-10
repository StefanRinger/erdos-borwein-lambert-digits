import LambertDigits.Probability.LogarithmicLimit

/-!
# Logarithmic scale averages and exceptional quantities

Every integral in this file is on a finite interval above one.
Its integrability follows from boundedness; global integrability
on the positive half-line is not assumed.
-/
noncomputable section
open scoped Classical Topology
open MeasureTheory Set Filter
namespace LambertDigits.Probability

/-- Logarithmic exceptional measure up to each real endpoint X. -/
def logScalesException (Y : Set ℝ) (X : ℝ) : ℝ :=
  ∫ u in Ioc (1 : ℝ) X, Yᶜ.indicator (fun u : ℝ => u⁻¹) u

/-- The logarithmic density is one at all endpoints. -/
def logDensityOne (Y : Set ℝ) : Prop :=
  Tendsto (fun X : ℝ => logScalesException Y X / Real.log X) atTop (𝓝 0)

/-- The logarithmic weight kernel is integrable on each finite interval. -/
theorem log_scales_weight_integrable (X : ℝ) :
    IntegrableOn (fun u : ℝ => u⁻¹) (Ioc (1 : ℝ) X) := by
  have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc (1 : ℝ) X) := by
    apply continuousOn_id.inv₀
    intro u hu
    change u ≠ 0
    linarith [hu.1]
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The exact total mass log X, with no additional normalization factor. -/
theorem log_scales_weight_integral {X : ℝ} (hX : 1 ≤ X) :
    (∫ u in Ioc (1 : ℝ) X, u⁻¹) = Real.log X := by
  rw [← intervalIntegral.integral_of_le hX, integral_inv_of_pos (by norm_num)
    (by linarith : 0 < X)]
  simp

theorem log_scales_exception_integrable {Y : Set ℝ} (hY : MeasurableSet Y) (X : ℝ) :
    IntegrableOn (Yᶜ.indicator (fun u : ℝ => u⁻¹)) (Ioc (1 : ℝ) X) :=
  (log_scales_weight_integrable X).indicator hY.compl

theorem log_scales_exception_nonneg (Y : Set ℝ) (X : ℝ) : 0 ≤ logScalesException Y X := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simp only [Set.indicator_apply]
  split_ifs
  · exact inv_nonneg.mpr (by linarith [hu.1])
  · exact le_rfl

/-- A fixed initial segment costs exactly log T. -/
theorem log_scales_initial_integral {T X : ℝ} (hT : 1 ≤ T) (hTX : T ≤ X) :
    (∫ u in Ioc (1 : ℝ) X, (Iic T).indicator (fun u : ℝ => u⁻¹) u) = Real.log T := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic T ∩ Ioc (1 : ℝ) X = Ioc (1 : ℝ) T := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨huT, hu1, _⟩
      exact ⟨hu1, huT⟩
    · rintro ⟨hu1, huT⟩
      exact ⟨huT, hu1, huT.trans hTX⟩
  rw [he]
  exact log_scales_weight_integral hT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The logarithmic average of a Banach-space-valued scale statistic. -/
def logScalesMean (G : ℝ → E) (X : ℝ) : E :=
  (Real.log X)⁻¹ • ∫ u in Ioc (1 : ℝ) X, u⁻¹ • G u

/-- Measurability and a norm bound suffice locally for the Bochner integrand. -/
theorem log_scales_integrand_integrable {G : ℝ → E} (hG : StronglyMeasurable G)
    {B : ℝ} (hB : ∀ u, 1 ≤ u → ‖G u‖ ≤ B) (X : ℝ) :
    IntegrableOn (fun u : ℝ => u⁻¹ • G u) (Ioc (1 : ℝ) X) := by
  apply ((log_scales_weight_integrable X).mul_const B).mono'
  · exact (measurable_id.inv.stronglyMeasurable.smul hG).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [hu.1]))]
    exact mul_le_mul_of_nonneg_left (hB u hu.1.le) (inv_nonneg.mpr (by linarith [hu.1]))

/-- The normalized average of a constant is exactly that constant. -/
theorem log_scales_mean_constant (b : E) {X : ℝ} (hX : 1 < X) :
    logScalesMean (fun _ => b) X = b := by
  rw [logScalesMean, integral_smul_const, log_scales_weight_integral hX.le,
    smul_smul, inv_mul_cancel₀ (Real.log_pos hX).ne', one_smul]

/-- Centering passes exactly through the integral before the norm estimate. -/
theorem log_scales_mean_sub {G : ℝ → E} (hG : StronglyMeasurable G)
    {B : ℝ} (hB : ∀ u, 1 ≤ u → ‖G u‖ ≤ B) (b : E) {X : ℝ} (hX : 1 < X) :
    logScalesMean G X - b = logScalesMean (fun u => G u - b) X := by
  calc
    _ = logScalesMean G X - logScalesMean (fun _ => b) X := by
      rw [log_scales_mean_constant b hX]
    _ = _ := by
      unfold logScalesMean
      simp only [smul_sub]
      rw [integral_sub (log_scales_integrand_integrable hG hB X)
        ((log_scales_weight_integrable X).smul_const b), smul_sub]

#print axioms log_scales_weight_integral
#print axioms log_scales_integrand_integrable
#print axioms log_scales_mean_sub
end LambertDigits.Probability
