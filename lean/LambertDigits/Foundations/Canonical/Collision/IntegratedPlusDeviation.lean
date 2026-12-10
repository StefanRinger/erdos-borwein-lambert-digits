import LambertDigits.Foundations.Canonical.Collision.FourierPlus
import LambertDigits.Foundations.Canonical.Collision.IntegratedDeviation
import LambertDigits.Collision.LowFrequencyPlusClosure

/-!
# Absolute integrated collisions with the plus sign

The same actual absolute error is integrated after
reflection of the Fourier exponent. The boundary majorant agrees with that
of the minus case; here the large-distance deviation comes from the moment
at the earlier source.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Collision

/-- Absolute integrated deviation, not merely the positive excess. -/
theorem integrated_plus_upper_bound {X ε : ℝ} (hX : 1 < X) (hL : 4 ≤ L₀ X)
    (hLow : ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖deepPlusContribution X u - (1 / 2 : ℂ)‖ ≤ ε) :
    logarithmicMean absolutePlus X ≤ (boundaryErrorMinus X + ε) / 2 +
      logarithmicMean (fun u => ‖highPlusContribution X u‖) X := by
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hs0 : 0 < Real.sqrt X := lt_of_lt_of_le zero_lt_one hs
  have hc : Integrable (fun u : ℝ => (boundaryErrorMinus X + ε) / u) (scalesMass X) :=
    weighted_integrable_on_of_local_bound measurable_const hs
      (abs_nonneg (boundaryErrorMinus X + ε)) (fun _ _ => le_rfl)
  have hh := norm_high_plus_contribution_div_integrable hX.le
  have hi := absolute_plus_integrable (b := X) hs
  have hmono : (∫ u in Set.Icc (Real.sqrt X) X, absolutePlus u / u) ≤
      ∫ u in Set.Icc (Real.sqrt X) X,
        ((boundaryErrorMinus X + ε) / u + ‖highPlusContribution X u‖ / u) := by
    apply integral_mono_ae hi (hc.add hh)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu1 : 1 ≤ u := hs.trans hu.1
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hbase := absolute_plus_le_frequency_error hL hu0
    have hfar := far_plus_le hu1 hu.2
    have hend : (H X : ℝ) ^ 2 / u ≤ (H X : ℝ) ^ 2 / Real.sqrt X :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs0 hu.1
    have hl := hLow u hu.1 hu.2
    have hpoint : absolutePlus u ≤ boundaryErrorMinus X + ε + ‖highPlusContribution X u‖ := by
      unfold absolutePlus boundaryErrorMinus
      linarith
    simpa only [Pi.add_apply, add_div] using div_le_div_of_nonneg_right hpoint hu0.le
  simp only [scalesMass] at hc hh
  rw [integral_add hc hh] at hmono
  have hd := div_le_div_of_nonneg_right hmono (Real.log_pos hX).le
  rw [add_div] at hd
  change logarithmicMean absolutePlus X ≤
    logarithmicMean (fun _ => boundaryErrorMinus X + ε) X +
      logarithmicMean (fun u => ‖highPlusContribution X u‖) X at hd
  rw [logarithmic_mean_const _ hX] at hd
  exact hd

/-- The only analytic contract still to be supplied is the concrete
low-frequency kernel sum. The high-frequency part, distant pairs, endpoints
and integration are all established within this theorem. -/
theorem integrated_collision_plus_of_low (hImport : correlationImport)
    (hLow : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X → ‖deepPlusContribution X u - (1 / 2 : ℂ)‖ ≤ ε) : integratedCollisionPlus := by
  have he : Tendsto (fun X => boundaryErrorMinus X / 2 +
      logarithmicMean (fun u => ‖highPlusContribution X u‖) X) atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using
      (boundary_error_minus_tendsto.div_const 2).add (high_frequency_plus_tendsto hImport)
  rw [integratedCollisionPlus, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLow ε hε, he.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop (1 : ℝ), L₀_tendsto.eventually_ge_atTop 4] with X hl herr hX hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (logarithmic_mean_nonneg absolute_plus_nonneg hX.le)]
  have hh := integrated_plus_upper_bound hX hL hl
  linarith

theorem integrated_collision_plus_of_model (hImport : correlationImport)
    (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) : integratedCollisionPlus :=
  integrated_collision_plus_of_low hImport (low_frequency_plus_of_model hModell)

#print axioms integrated_collision_plus_of_model

end LambertDigits.Collision
