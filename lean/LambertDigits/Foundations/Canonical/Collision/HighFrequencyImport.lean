import LambertDigits.Collision.HighFrequency
import LambertDigits.Foundations.Canonical.Collision.ImportApplication

/-! # The high-frequency contribution vanishes using only Proposition

All analytic interchange steps and all measurability requirements have
already been established. The only hypothesis of the two concrete limit
theorems is `correlationImport`; Lemma is not needed here.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Collision

theorem logarithmic_mean_norm_nonneg (F : ℝ → ℂ) {X : ℝ} (hX : 1 ≤ X) :
    0 ≤ logarithmicMean (fun u => ‖F u‖) X := by
  unfold logarithmicMean
  apply div_nonneg _ (Real.log_nonneg hX)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact div_nonneg (norm_nonneg _) ((Real.sqrt_nonneg X).trans hu.1)

theorem high_contribution_tendsto_of_import_bound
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
    Tendsto (fun X => logarithmicMean (fun u => ‖highContribution g₁ g₂ X u‖) X)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact logarithmic_mean_norm_nonneg _ hX
  · filter_upwards [hImport, eventually_ge_atTop (2 : ℝ),
      lambda_tendsto.eventually_ge_atTop 1] with X hI hX hl
    exact high_contribution_log_le g₁ g₂ h₁ h₂ hb₁ hb₂ (by linarith) (by linarith)
      (mul_nonneg hC.le (Real.exp_pos _).le) hI
  · simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C

def highOmegaContribution (X u : ℝ) : ℂ :=
  highContribution (fun θ => omegaTest (-θ)) omegaTest X u

/-- the actual unmarked high-frequency error in
absolute logarithmic mean. All outer parameters depend on X. -/
theorem high_frequency_minus_tendsto (hImport : correlationImport) :
    Tendsto (fun X => logarithmicMean (fun u => ‖highOmegaContribution X u‖) X)
      atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_import_omega hImport
  apply high_contribution_tendsto_of_import_bound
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

def highTauCharacterContribution {q : ℕ} (χ ψ : DirichletCharacter ℂ q) (X u : ℝ) : ℂ :=
  highContribution (fun θ => tauCharacterTest χ (-θ)) (tauCharacterTest ψ) X u

/-- The same fully integrated high-frequency theorem for every character pair.
The import constants are independent of the modulus and the characters. -/
theorem high_frequency_tau_character_tendsto (hImport : correlationImport)
    {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    Tendsto (fun X => logarithmicMean
      (fun u => ‖highTauCharacterContribution χ ψ X u‖) X) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_import_tau_character hImport
  apply high_contribution_tendsto_of_import_bound
    (fun θ => tauCharacterTest χ (-θ)) (tauCharacterTest ψ)
    (fun n => ((continuous_tauCharacterTest_frequency χ n).comp continuous_neg).measurable)
    (fun n => (continuous_tauCharacterTest_frequency ψ n).measurable)
    (fun θ n => (tauCharacterTest_oneBoundedMultiplicative χ (-θ)).1 n)
    (fun θ n => (tauCharacterTest_oneBoundedMultiplicative ψ θ).1 n) ha hC
  filter_upwards [hc] with X hX
  intro θ hθ b hb
  have hb₁ : 1 ≤ b := (mem_Icc.mp hb).1
  have hb₂ : b ≤ H X := (mem_Icc.mp hb).2
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < b))
  have hbound : |((b : ℤ) : ℝ)| ≤ (H X : ℝ) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))] using
      (Nat.cast_le.mpr hb₂ : (b : ℝ) ≤ (H X : ℝ))
  exact hX q χ ψ θ hθ (b : ℤ) hb0 hbound

#print axioms high_frequency_minus_tendsto
#print axioms high_frequency_tau_character_tendsto

end LambertDigits.Collision
