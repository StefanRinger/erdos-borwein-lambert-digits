import LambertDigits.Foundations.Canonical.Collision.FourierDecomposition
import LambertDigits.Collision.GlobalMertens
import LambertDigits.Foundations.Canonical.Collision.ScalesLocal

/-!
# From the low-frequency kernel sum to the absolute integrated collision

The import is used only for the high-frequency part. The actual absolute
deviation of Cminus is integrated; neither a positive excess nor a
frequency-dependent selection of good scales is substituted for it.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem logarithmic_mean_nonneg {F : ℝ → ℝ} (hF : ∀ u, 0 ≤ F u)
    {X : ℝ} (hX : 1 ≤ X) : 0 ≤ logarithmicMean F X := by
  unfold logarithmicMean
  apply div_nonneg _ (Real.log_nonneg hX)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact div_nonneg (hF u) ((Real.sqrt_nonneg X).trans hu.1)

/-- The square-root window has normalized logarithmic mass exactly 1/2. -/
theorem logarithmic_mean_const (c : ℝ) {X : ℝ} (hX : 1 < X) :
    logarithmicMean (fun _ => c) X = c / 2 := by
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hsX : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX.le)
  have hlog : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hi : (∫ u in Set.Icc (Real.sqrt X) X, c / u) = c * (Real.log X / 2) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hsX, integral_inv_of_pos hs hX0,
      Real.log_div hX0.ne' hs.ne', Real.log_sqrt hX0.le]
    ring
  unfold logarithmicMean
  rw [hi]
  field_simp

theorem high_omega_contribution_div_integrable {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => highOmegaContribution X u / (u : ℂ)) (scalesMass X) := by
  let f : ℕ → ℝ → ℝ → ℂ := fun b θ u =>
    (highFactor X b θ * normalizedCorrelation (omegaTest (-θ)) (omegaTest θ)
      1 0 0 (b : ℤ) u) / (u : ℂ)
  have hf (b : ℕ) : Integrable (Function.uncurry (f b))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_prod
      (fun θ => omegaTest (-θ)) omegaTest
      (fun n => ((continuous_omegaTest_frequency n).comp continuous_neg).measurable)
      (fun n => (continuous_omegaTest_frequency n).measurable)
      (fun θ n => (omegaTest_oneBoundedMultiplicative (-θ)).1 n)
      (fun θ n => (omegaTest_oneBoundedMultiplicative θ).1 n)
      (highFactor X b) (high_factor_continuous X b).measurable
      (fun θ => (norm_high_factor X b θ).le.trans (high_weight_le_one X θ)) 0 0 b hX
  have hs := integrable_finsetSum (Icc 1 (H X))
    (fun b _ => (hf b).integral_prod_right)
  simpa only [f, Function.uncurry, integral_div, ← sum_div, highOmegaContribution, highContribution] using hs

theorem norm_high_omega_contribution_div_integrable {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => ‖highOmegaContribution X u‖ / u) (scalesMass X) := by
  apply (high_omega_contribution_div_integrable hX).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)) hu.1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

def boundaryErrorMinus (X : ℝ) : ℝ :=
  farErrorMinus X + (H X : ℝ) ^ 2 / Real.sqrt X

theorem boundary_error_minus_tendsto : Tendsto boundaryErrorMinus atTop (𝓝 0) := by
  change Tendsto (fun X => farErrorMinus X + (H X : ℝ) ^ 2 / Real.sqrt X) atTop (𝓝 0)
  simpa only [add_zero] using
    far_error_minus_tendsto.add H_sq_div_sqrt_tendsto

/-- Absolute integrated deviation, not merely the positive excess. -/
theorem integrated_minus_upper_bound {X ε : ℝ} (hX : 1 < X) (hL : 4 ≤ L₀ X)
    (hLow : ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖deepOmegaContribution X u - (1 / 2 : ℂ)‖ ≤ ε) :
    logarithmicMean absoluteMinus X ≤ (boundaryErrorMinus X + ε) / 2 +
      logarithmicMean (fun u => ‖highOmegaContribution X u‖) X := by
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hs0 : 0 < Real.sqrt X := lt_of_lt_of_le zero_lt_one hs
  have hc : Integrable (fun u : ℝ => (boundaryErrorMinus X + ε) / u) (scalesMass X) :=
    weighted_integrable_on_of_local_bound measurable_const hs
      (abs_nonneg (boundaryErrorMinus X + ε)) (fun _ _ => le_rfl)
  have hh := norm_high_omega_contribution_div_integrable hX.le
  have hi := absolute_minus_integrable (b := X) hs
  have hmono : (∫ u in Set.Icc (Real.sqrt X) X, absoluteMinus u / u) ≤
      ∫ u in Set.Icc (Real.sqrt X) X,
        ((boundaryErrorMinus X + ε) / u + ‖highOmegaContribution X u‖ / u) := by
    apply integral_mono_ae hi (hc.add hh)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu1 : 1 ≤ u := hs.trans hu.1
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hbase := absolute_minus_le_frequency_error hL hu0
    have hfar := far_minus_le hu1 hu.2
    have hend : (H X : ℝ) ^ 2 / u ≤ (H X : ℝ) ^ 2 / Real.sqrt X :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs0 hu.1
    have hl := hLow u hu.1 hu.2
    have hpoint : absoluteMinus u ≤ boundaryErrorMinus X + ε + ‖highOmegaContribution X u‖ := by
      unfold absoluteMinus boundaryErrorMinus
      linarith
    simpa only [Pi.add_apply, add_div] using div_le_div_of_nonneg_right hpoint hu0.le
  simp only [scalesMass] at hc hh
  rw [integral_add hc hh] at hmono
  have hd := div_le_div_of_nonneg_right hmono (Real.log_pos hX).le
  rw [add_div] at hd
  change logarithmicMean absoluteMinus X ≤
    logarithmicMean (fun _ => boundaryErrorMinus X + ε) X +
      logarithmicMean (fun u => ‖highOmegaContribution X u‖) X at hd
  rw [logarithmic_mean_const _ hX] at hd
  exact hd

/-- The only analytic contract still to be supplied is the concrete
low-frequency kernel sum. The high-frequency part, distant pairs, endpoints
and integration are all established within this theorem. -/
theorem integrated_collision_minus_of_low (hImport : correlationImport)
    (hLow : lowFrequencyMinus) : integratedCollisionMinus := by
  have he : Tendsto (fun X => boundaryErrorMinus X / 2 +
      logarithmicMean (fun u => ‖highOmegaContribution X u‖) X) atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using
      (boundary_error_minus_tendsto.div_const 2).add (high_frequency_minus_tendsto hImport)
  rw [integratedCollisionMinus, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLow ε hε, he.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop (1 : ℝ), L₀_tendsto.eventually_ge_atTop 4] with X hl herr hX hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (logarithmic_mean_nonneg absolute_minus_nonneg hX.le)]
  have hh := integrated_minus_upper_bound hX hL hl
  linarith

theorem collision_analysis_minus_of_low (hLow : lowFrequencyAnalysisMinus) :
    collisionAnalysisMinus :=
  fun hImport hModell => integrated_collision_minus_of_low hImport (hLow hModell)

#print axioms integrated_collision_minus_of_low

end LambertDigits.Collision
