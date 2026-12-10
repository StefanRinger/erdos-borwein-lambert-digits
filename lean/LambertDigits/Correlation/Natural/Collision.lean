import LambertDigits.Correlation.Natural.HighFrequency
import LambertDigits.Foundations.Canonical.Collision.IntegratedTauDeviation
import LambertDigits.Collision.LowFrequencyClosure
import LambertDigits.Collision.LowFrequencyTauClosure
import LambertDigits.Sieve.Endpoints

/-! # Collisions at all real scales

The existing low-frequency calculation and boundary errors are already
uniform on the source window. Only the high-frequency contribution
is replaced by Correlation.
-/

noncomputable section
open Filter LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Correlation.Natural

/-- The simultaneous collision asymptotic throughout the root-scale window. -/
theorem minus_collision_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      |LambertDigits.Arithmetic.Model.Cminus u - 1 / 2| ≤ ε := by
  filter_upwards [low_frequency_minus_of_model LambertDigits.Sieve.model_lemma26_uniform
      (ε / 3) (by positivity),
    minus_high_frequency_uniform hAS (ε / 3) (by positivity),
    L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ),
    boundary_error_minus_tendsto.eventually (ge_mem_nhds (show 0 < ε / 3 by positivity))]
      with X hLow hHigh hL hX hRand
  intro u hu huX
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu
  have hu0 : 0 < u := by linarith
  have h := absolute_minus_le_frequency_error hL hu0
  have hfar := far_minus_le hu1 huX
  have hend := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ))
    (show 0 < Real.sqrt X by linarith [Real.one_le_sqrt.mpr hX]) hu
  have hlo := hLow u hu huX
  have hhi := hHigh u hu huX
  change boundaryErrorMinus X ≤ ε / 3 at hRand
  simp only [boundaryErrorMinus] at hRand
  linarith

/-- The minus-collision value converges without selecting scales. -/
theorem minus_collision_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto LambertDigits.Arithmetic.Model.Cminus atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [minus_collision_uniform hAS (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with u h hu
  have hsmall := h u (Real.sqrt_le_self_iff.mpr (Or.inr hu)) le_rfl
  simpa only [Real.dist_eq] using hsmall.trans_lt (half_lt_self hε)

/-- Every fixed mark class has its collision value at every scale. -/
theorem tau_collision_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) (γ : LambertDigits.Digits.Laws.OddResidue R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      |LambertDigits.Sieve.Shared.Ctau R γ u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2| ≤ ε := by
  filter_upwards [low_frequency_tau_of_model LambertDigits.Sieve.model_lemma26_uniform
      R hR γ (ε / 3) (by positivity),
    tau_high_frequency_uniform hAS R γ (ε / 3) (by positivity),
    L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ),
    boundary_error_minus_tendsto.eventually (ge_mem_nhds (show 0 < ε / 3 by positivity))]
      with X hLow hHigh hL hX hRand
  intro u hu huX
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu
  have hu0 : 0 < u := by linarith
  have h := absolute_tau_le_frequency_error R γ
    ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2) hL hu0
  have hfar := far_tau_le R γ hu1 huX
  have hend := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ))
    (show 0 < Real.sqrt X by linarith [Real.one_le_sqrt.mpr hX]) hu
  have hlo := hLow u hu huX
  have hhi := hHigh u hu huX
  change boundaryErrorMinus X ≤ ε / 3 at hRand
  simp only [boundaryErrorMinus] at hRand
  linarith

theorem tau_collision_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (LambertDigits.Sieve.Shared.Ctau R γ) atTop
      (𝓝 ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tau_collision_uniform hAS R hR γ (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with u h hu
  have hsmall := h u (Real.sqrt_le_self_iff.mpr (Or.inr hu)) le_rfl
  simpa only [Real.dist_eq] using hsmall.trans_lt (half_lt_self hε)

/-- The paper's `G_R` is exactly the existing absolute deviation. -/
def G (R : ℕ) (u : ℝ) : ℝ := absoluteTau LambertDigits.Digits.Laws.elementaryMarkDensity R u

theorem g_tendsto_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) : Tendsto (G R) atTop (𝓝 0) := by
  have h (γ : LambertDigits.Digits.Laws.OddResidue R) :=
    ((tau_collision_from_theorem_as hAS R hR γ).sub_const
      ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2)).abs
  change Tendsto (fun u : ℝ => ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
    |LambertDigits.Sieve.Shared.Ctau R γ u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2|)
      atTop (𝓝 0)
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun γ _ => h γ)

/-- The supremum estimate is stated without choosing a maximizer. -/
theorem g_uniform_from_root_scale (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → G R u ≤ ε := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((g_tendsto_from_theorem_as hAS R hR).eventually (ge_mem_nhds hε))
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop U] with X hX
  intro u hu
  exact hU u (hX.trans hu)

#print axioms minus_collision_from_theorem_as
#print axioms tau_collision_from_theorem_as
#print axioms g_tendsto_from_theorem_as
#print axioms g_uniform_from_root_scale

end LambertDigits.Correlation.Natural
