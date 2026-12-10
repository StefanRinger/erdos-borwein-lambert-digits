import LambertDigits.Collision.CorrelationIntegrability
import LambertDigits.Collision.FubiniBound
import LambertDigits.Collision.Truncation
import LambertDigits.Collision.TestFunctions

/-!
# The high frequency contribution: first u, then frequency, then gap

Paper 2476–2489. The following theorem has no additional measurability
assumption: the actual arithmetic correlations are integrable on the
fixed product window. A bound `B` from the imported theorem is summed
over frequency and source gap only after taking the absolute value
and the scale integral.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace LambertDigits.Collision

def highFactor (X : ℝ) (b : ℕ) (θ : ℝ) : ℂ :=
  (highWeight X θ : ℂ) * ePhase (-θ * (b : ℝ))

theorem high_factor_continuous (X : ℝ) (b : ℕ) : Continuous (highFactor X b) :=
  ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
    (continuous_ePhase.comp (continuous_neg.mul continuous_const)))

theorem norm_high_factor (X : ℝ) (b : ℕ) (θ : ℝ) :
    ‖highFactor X b θ‖ = highWeight X θ := by
  simp [highFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (high_weight_nonneg X θ)]

def highContribution (g₁ g₂ : ℝ → ℕ → ℂ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ θ, highFactor X b θ *
    normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u ∂frequencyMass

theorem high_contribution_log_le
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    {X B : ℝ} (hX : 1 < X) (hLambda : 0 < lambda X) (hB : 0 ≤ B)
    (hImport : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ b ∈ Icc 1 (H X),
        logarithmicMean
          (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u‖) X ≤ B) :
    logarithmicMean (fun u => ‖highContribution g₁ g₂ X u‖) X ≤ (H X : ℝ) * B := by
  let f : ℕ → ℝ → ℝ → ℂ := fun b θ u =>
    (highFactor X b θ * normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u) /
      (u : ℂ)
  have hf (b : ℕ) : Integrable (Function.uncurry (f b))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_prod g₁ g₂ h₁ h₂ hb₁ hb₂
      (highFactor X b) (high_factor_continuous X b).measurable
      (fun θ => (norm_high_factor X b θ).le.trans (high_weight_le_one X θ))
      0 0 (b : ℤ) hX.le
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hinner (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ∀ᵐ θ ∂frequencyMass, (∫ u, ‖f b θ u‖ ∂scalesMass X) ≤ B * Real.log X := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    by_cases hz : highWeight X θ = 0
    · simpa [f, highFactor, hz] using mul_nonneg hB hlog.le
    · have hd : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ :=
        high_weight_support hLambda (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      have hi := integrable_normalized_correlation_div (g₁ θ) (g₂ θ)
        (hb₁ θ) (hb₂ θ) 0 0 (b : ℤ) hX.le
      have hnorm : (∫ u, ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u /
          (u : ℂ)‖ ∂scalesMass X) =
          logarithmicMean
            (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u‖) X *
              Real.log X := by
        rw [logarithmicMean, div_mul_cancel₀ _ hlog.ne']
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have hu0 : 0 < u := lt_of_lt_of_le
          (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
        simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      calc
        _ ≤ ∫ u, ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u /
              (u : ℂ)‖ ∂scalesMass X := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hi.norm
          exact Filter.Eventually.of_forall fun u => by
            simp only [f, mul_div_assoc, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _)
              ((norm_high_factor X b θ).le.trans (high_weight_le_one X θ))
        _ = _ := hnorm
        _ ≤ B * Real.log X := mul_le_mul_of_nonneg_right (hImport θ hd b hb) hlog.le
  have htotal := integral_norm_sum_frequency_le (Icc 1 (H X)) f
    (fun b _ => hf b) hinner
  rw [frequency_mass_real_univ, mul_one] at htotal
  have heq : (∫ u, ‖∑ b ∈ Icc 1 (H X), ∫ θ, f b θ u ∂frequencyMass‖ ∂scalesMass X) =
      ∫ u in Set.Icc (Real.sqrt X) X, ‖highContribution g₁ g₂ X u‖ / u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu0 : 0 < u := lt_of_lt_of_le
      (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
    simp only [f, integral_div, ← sum_div, highContribution, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  rw [heq] at htotal
  have hc : (Icc 1 (H X)).card = H X := by simp
  rw [hc] at htotal
  unfold logarithmicMean
  exact (div_le_iff₀ hlog).mpr (by simpa only [mul_assoc] using htotal)

end LambertDigits.Collision
