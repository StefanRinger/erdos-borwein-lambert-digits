import LambertDigits.Probability.LogScalesFromTwo
import LambertDigits.Probability.ScalesMeasurability
import LambertDigits.Probability.LogScalesMean

/-! # Corollary in full: from good scales to logarithmic frequency

The good-scale set is measurable and has logarithmic density one
at every endpoint. No convergence outside this set is required.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical Topology
open MeasureTheory Filter
namespace LambertDigits.Probability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Both logarithmic averages are the same actually integrated quantity. -/
theorem scales_log_mean_eq_log_scales_mean (a : ℕ → E) :
    scalesLogMean a = logScalesMean (scalesMean a) := rfl

/-- Corollary, including the preceding good-scale step.
-/
theorem logarithmic_frequency_of_good_scales (a : ℕ → E) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ m, ‖a m‖ ≤ B) {Y : Set ℝ}
    (hY : MeasurableSet Y) (hd : logDensityOne Y) (b : E)
    (hgut : Tendsto (scalesMean a) (atTop ⊓ 𝓟 Y) (𝓝 b)) :
    Tendsto (harmonicFrequency a) atTop (𝓝 b) := by
  apply logarithmic_frequency_of_scale_mean a hB ha b
  rw [scales_log_mean_eq_log_scales_mean]
  exact log_scales_mean_tendsto hY hd (scales_mean_strong_measurable a)
    (fun u hu => scales_mean_norm_bound a hB ha hu) b hgut

/-- The paper formulation with mere boundedness of the fixed summand sequence. -/
theorem corollary316 (a : ℕ → E) (ha : ∃ B : ℝ, ∀ m, ‖a m‖ ≤ B)
    {Y : Set ℝ} (hY : MeasurableSet Y) (hd : logDensityOne Y) (b : E)
    (hgut : Tendsto (scalesMean a) (atTop ⊓ 𝓟 Y) (𝓝 b)) :
    Tendsto (harmonicFrequency a) atTop (𝓝 b) := by
  obtain ⟨B, hB⟩ := ha
  exact logarithmic_frequency_of_good_scales a ((norm_nonneg (a 0)).trans (hB 0)) hB hY hd b hgut

/-- The literal paper normalization of good scales over [2,X]. -/
theorem corollary316_paper (a : ℕ → E) (ha : ∃ B : ℝ, ∀ m, ‖a m‖ ≤ B)
    {Y : Set ℝ} (hY : MeasurableSet Y) (hd : logDensityOneFromTwo Y) (b : E)
    (hgut : Tendsto (scalesMean a) (atTop ⊓ 𝓟 Y) (𝓝 b)) :
    Tendsto (harmonicFrequency a) atTop (𝓝 b) :=
  corollary316 a ha hY ((log_density_one_iff_from_two hY).mpr hd) b hgut

#print axioms corollary316_paper

#print axioms logarithmic_frequency_of_good_scales
#print axioms corollary316
end LambertDigits.Probability
