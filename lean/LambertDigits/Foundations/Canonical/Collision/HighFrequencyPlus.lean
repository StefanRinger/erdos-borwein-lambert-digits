import LambertDigits.Foundations.Canonical.Collision.HighFrequencyImport

/-! # High frequencies for the plus defect

Paper Proposition, lines 2425–2489, binary plus variant:
compared with the minus case, ω(n+b)−ω(n)+b has the phase factor e(θb).
The multiplicative tests remain ω(-θ) and ω(θ). The proof first integrates
the absolute correlation over u, then over θ, and only finally sums over b;
all outer parameters remain tied to X.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def highPlusFactor (X : ℝ) (b : ℕ) (θ : ℝ) : ℂ :=
  (highWeight X θ : ℂ) * ePhase (θ * (b : ℝ))

theorem high_plus_factor_continuous (X : ℝ) (b : ℕ) : Continuous (highPlusFactor X b) :=
  ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
    (continuous_ePhase.comp (continuous_id.mul continuous_const)))

theorem norm_high_plus_factor (X : ℝ) (b : ℕ) (θ : ℝ) :
    ‖highPlusFactor X b θ‖ = highWeight X θ := by
  simp [highPlusFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (high_weight_nonneg X θ)]

def highPlusGeneral (g₁ g₂ : ℝ → ℕ → ℂ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ θ, highPlusFactor X b θ *
    normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u ∂frequencyMass

theorem high_plus_general_log_le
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
    logarithmicMean (fun u => ‖highPlusGeneral g₁ g₂ X u‖) X ≤ (H X : ℝ) * B := by
  let f : ℕ → ℝ → ℝ → ℂ := fun b θ u =>
    (highPlusFactor X b θ * normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u) /
      (u : ℂ)
  have hf (b : ℕ) : Integrable (Function.uncurry (f b))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_prod g₁ g₂ h₁ h₂ hb₁ hb₂
      (highPlusFactor X b) (high_plus_factor_continuous X b).measurable
      (fun θ => (norm_high_plus_factor X b θ).le.trans (high_weight_le_one X θ))
      0 0 (b : ℤ) hX.le
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hinner (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ∀ᵐ θ ∂frequencyMass, (∫ u, ‖f b θ u‖ ∂scalesMass X) ≤ B * Real.log X := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    by_cases hz : highWeight X θ = 0
    · simpa [f, highPlusFactor, hz] using mul_nonneg hB hlog.le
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
              ((norm_high_plus_factor X b θ).le.trans (high_weight_le_one X θ))
        _ = _ := hnorm
        _ ≤ B * Real.log X := mul_le_mul_of_nonneg_right (hImport θ hd b hb) hlog.le
  have htotal := integral_norm_sum_frequency_le (Icc 1 (H X)) f
    (fun b _ => hf b) hinner
  rw [frequency_mass_real_univ, mul_one] at htotal
  have heq : (∫ u, ‖∑ b ∈ Icc 1 (H X), ∫ θ, f b θ u ∂frequencyMass‖ ∂scalesMass X) =
      ∫ u in Set.Icc (Real.sqrt X) X, ‖highPlusGeneral g₁ g₂ X u‖ / u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu0 : 0 < u := lt_of_lt_of_le
      (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
    simp only [f, integral_div, ← sum_div, highPlusGeneral, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  rw [heq] at htotal
  have hc : (Icc 1 (H X)).card = H X := by simp
  rw [hc] at htotal
  unfold logarithmicMean
  exact (div_le_iff₀ hlog).mpr (by simpa only [mul_assoc] using htotal)

theorem high_plus_general_tendsto_of_import_bound
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hImport : ∀ᶠ X : ℝ in atTop,
      ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ b ∈ Icc 1 (H X),
        logarithmicMean
          (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u‖) X ≤
            C * Real.exp (-a * Real.sqrt (lambda X))) :
    Tendsto (fun X => logarithmicMean (fun u => ‖highPlusGeneral g₁ g₂ X u‖) X)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact logarithmic_mean_norm_nonneg _ hX
  · filter_upwards [hImport, eventually_ge_atTop (2 : ℝ),
      lambda_tendsto.eventually_ge_atTop 1] with X hI hX hl
    exact high_plus_general_log_le g₁ g₂ h₁ h₂ hb₁ hb₂ (by linarith) (by linarith)
      (mul_nonneg hC.le (Real.exp_pos _).le) hI
  · simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C

def highPlusContribution (X u : ℝ) : ℂ :=
  highPlusGeneral (fun θ => omegaTest (-θ)) omegaTest X u

/-- the actual unmarked plus high-frequency error in
absolute logarithmic mean. All outer parameters depend on X. -/
theorem high_frequency_plus_tendsto (hImport : correlationImport) :
    Tendsto (fun X => logarithmicMean (fun u => ‖highPlusContribution X u‖) X)
      atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_import_omega hImport
  apply high_plus_general_tendsto_of_import_bound
    (fun θ => omegaTest (-θ)) omegaTest
    (fun n => ((continuous_omegaTest_frequency n).comp continuous_neg).measurable)
    (fun n => (continuous_omegaTest_frequency n).measurable)
    (fun θ n => (omegaTest_oneBoundedMultiplicative (-θ)).1 n)
    (fun θ n => (omegaTest_oneBoundedMultiplicative θ).1 n) ha hC
  filter_upwards [hc] with X hX
  intro θ hθ b hb
  have hb₁ : 1 ≤ b := (mem_Icc.mp hb).1
  have hb₂ : b ≤ H X := (mem_Icc.mp hb).2
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < b))
  have hbound : |((b : ℤ) : ℝ)| ≤ (H X : ℝ) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))] using
      (Nat.cast_le.mpr hb₂ : (b : ℝ) ≤ (H X : ℝ))
  exact hX θ hθ (b : ℤ) hb0 hbound

theorem high_plus_contribution_div_integrable {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => highPlusContribution X u / (u : ℂ)) (scalesMass X) := by
  let f : ℕ → ℝ → ℝ → ℂ := fun b θ u =>
    (highPlusFactor X b θ * normalizedCorrelation (omegaTest (-θ)) (omegaTest θ)
      1 0 0 (b : ℤ) u) / (u : ℂ)
  have hf (b : ℕ) : Integrable (Function.uncurry (f b))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_prod
      (fun θ => omegaTest (-θ)) omegaTest
      (fun n => ((continuous_omegaTest_frequency n).comp continuous_neg).measurable)
      (fun n => (continuous_omegaTest_frequency n).measurable)
      (fun θ n => (omegaTest_oneBoundedMultiplicative (-θ)).1 n)
      (fun θ n => (omegaTest_oneBoundedMultiplicative θ).1 n)
      (highPlusFactor X b) (high_plus_factor_continuous X b).measurable
      (fun θ => (norm_high_plus_factor X b θ).le.trans (high_weight_le_one X θ)) 0 0 b hX
  have hs := integrable_finsetSum (Icc 1 (H X))
    (fun b _ => (hf b).integral_prod_right)
  simpa only [f, Function.uncurry, integral_div, ← sum_div, highPlusContribution, highPlusGeneral] using hs

theorem norm_high_plus_contribution_div_integrable {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => ‖highPlusContribution X u‖ / u) (scalesMass X) := by
  apply (high_plus_contribution_div_integrable hX).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)) hu.1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

#print axioms high_frequency_plus_tendsto
#print axioms high_plus_contribution_div_integrable
#print axioms norm_high_plus_contribution_div_integrable

end LambertDigits.Collision
