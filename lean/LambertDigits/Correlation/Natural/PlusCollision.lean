import LambertDigits.Correlation.Natural.HighFrequency
import LambertDigits.Correlation.Natural.Dilation
import LambertDigits.Foundations.Canonical.Collision.IntegratedPlusDeviation

/-! The reflected plus kernel has the same pointwise high-frequency majorant.
The existing plus low-frequency calculation and boundary majorant are retained. -/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical Topology

namespace LambertDigits.Correlation.Natural

theorem high_plus_general_pointwise_le (g₁ g₂ : ℝ → ℕ → ℂ)
    {X u B : ℝ} (hl : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ b ∈ Icc 1 (H X),
        ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u‖ ≤ B) :
    ‖highPlusGeneral g₁ g₂ X u‖ ≤ (H X : ℝ) * B := by
  have hb (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ‖∫ θ, highPlusFactor X b θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u ∂frequencyMass‖ ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun θ => highPlusFactor X b θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u) (C := B)
    rw [frequency_mass_real_univ, mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with θ hθ
    rw [norm_mul, norm_high_plus_factor]
    by_cases hz : highWeight X θ = 0
    · simpa only [hz, zero_mul] using hB
    · have hd := high_weight_support hl (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X θ)).trans
        (hCorr θ hd b hb)
  unfold highPlusGeneral
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

theorem plus_high_frequency_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖highPlusContribution X u‖ ≤ ε := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_omega_from_theorem_as hAS
  have hlim : Tendsto (fun X => (H X : ℝ) * (C * Real.exp (-a * Real.sqrt (lambda X))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hc, lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hl hsmall
  intro u hu huX
  refine (high_plus_general_pointwise_le (fun θ => omegaTest (-θ)) omegaTest
    hl (mul_nonneg hC.le (Real.exp_pos _).le) ?_).trans hsmall
  intro θ hθ b hb
  obtain ⟨hb1, hbH⟩ := mem_Icc.mp hb
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbound : |((b : ℤ) : ℝ)| ≤ H X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hbH : (b : ℝ) ≤ H X)
  exact hX θ hθ b hb0 hbound u hu huX

theorem plus_collision_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      |LambertDigits.Arithmetic.Model.Cplus u - 1 / 2| ≤ ε := by
  filter_upwards [low_frequency_plus_of_model LambertDigits.Sieve.model_lemma26_uniform
      (ε / 3) (by positivity),
    plus_high_frequency_uniform hAS (ε / 3) (by positivity),
    L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ),
    boundary_error_minus_tendsto.eventually (ge_mem_nhds (show 0 < ε / 3 by positivity))]
      with X hLow hHigh hL hX hRand
  intro u hu huX
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu
  have hu0 : 0 < u := by linarith
  have h := absolute_plus_le_frequency_error hL hu0
  have hfar := far_plus_le hu1 huX
  have hend := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ))
    (show 0 < Real.sqrt X by linarith [Real.one_le_sqrt.mpr hX]) hu
  have hlo := hLow u hu huX
  have hhi := hHigh u hu huX
  change boundaryErrorMinus X ≤ ε / 3 at hRand
  simp only [boundaryErrorMinus] at hRand
  linarith

/-- The plus-collision value converges without selecting scales. -/
theorem plus_collision_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [plus_collision_uniform hAS (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with u h hu
  have hsmall := h u (Real.sqrt_le_self_iff.mpr (Or.inr hu)) le_rfl
  simpa only [Real.dist_eq] using hsmall.trans_lt (half_lt_self hε)

theorem excess_plus_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0) := by
  have habs : Tendsto absolutePlus atTop (𝓝 0) := by
    change Tendsto (fun u : ℝ => |LambertDigits.Arithmetic.Model.Cplus u - 1 / 2|) atTop (𝓝 0)
    simpa only [absolutePlus, sub_self, abs_zero] using
      ((plus_collision_from_theorem_as hAS).sub_const (1 / 2)).abs
  exact squeeze_zero excess_plus_nonneg excess_plus_le_absolute
    (dilation_mean_tendsto_zero habs)

#print axioms high_plus_general_pointwise_le
#print axioms plus_high_frequency_uniform
#print axioms plus_collision_from_theorem_as
#print axioms excess_plus_from_theorem_as

end LambertDigits.Correlation.Natural
