import LambertDigits.Collision.MarkTest
import LambertDigits.Foundations.Canonical.Collision.ImportApplication
import LambertDigits.Foundations.Canonical.Collision.HighFrequencyImport

/-!
# The actual mark class in the integrated correlation import

Absolute value is taken before the scale integral.
The finite character expansion costs no additional constant because the
sum of the absolute values of its coefficients is exactly 1.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Collision

theorem integral_norm_finset_linear_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (c : ι → ℂ) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ‖∑ i ∈ s, c i * f i x‖ ∂μ) ≤
      ∑ i ∈ s, ‖c i‖ * ∫ x, ‖f i x‖ ∂μ := by
  have hi : Integrable (fun x => ∑ i ∈ s, ‖c i‖ * ‖f i x‖) μ :=
    integrable_finsetSum s (fun i hi => (hf i hi).norm.const_mul _)
  calc
    _ ≤ ∫ x, ∑ i ∈ s, ‖c i‖ * ‖f i x‖ ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hi
      exact Eventually.of_forall fun x => by
        simpa only [norm_mul] using norm_sum_le s (fun i => c i * f i x)
    _ = _ := by
      rw [integral_finsetSum s (fun i hi => (hf i hi).norm.const_mul _)]
      simp only [integral_const_mul]

theorem correlation_norm_integral_eq (g₁ g₂ : ℕ → ℂ) (b : ℤ)
    {X : ℝ} (hX : 1 < X) :
    (∫ u, ‖normalizedCorrelation g₁ g₂ 1 0 0 b u / (u : ℂ)‖ ∂scalesMass X) =
      logarithmicMean (fun u => ‖normalizedCorrelation g₁ g₂ 1 0 0 b u‖) X *
        Real.log X := by
  rw [logarithmicMean, div_mul_cancel₀ _ (Real.log_pos hX).ne']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
  simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

theorem tau_mark_correlation_log_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (θ : ℝ) (b : ℤ) {X B : ℝ} (hX : 1 < X)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (2 ^ R),
      logarithmicMean (fun u =>
        ‖normalizedCorrelation (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ)
          1 0 0 b u‖) X ≤ B) :
    logarithmicMean (fun u =>
      ‖normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
        1 0 0 b u‖) X ≤ B := by
  let c := fun p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R) =>
    characterCoefficient (markResidueUnit γ) p.1 *
      characterCoefficient (markResidueUnit γ) p.2
  let f := fun p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R) =>
    fun u : ℝ => normalizedCorrelation (tauCharacterTest p.1 (-θ))
      (tauCharacterTest p.2 θ) 1 0 0 b u / (u : ℂ)
  have hf p : Integrable (f p) (scalesMass X) :=
    integrable_normalized_correlation_div _ _
      (tauCharacterTest_oneBoundedMultiplicative p.1 (-θ)).1
      (tauCharacterTest_oneBoundedMultiplicative p.2 θ).1 0 0 b hX.le
  have heq u : normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
      1 0 0 b u / (u : ℂ) = ∑ p, c p * f p u := by
    rw [tau_mark_correlation_expansion]
    simp only [Fintype.sum_prod_type, c, f, Finset.sum_div, mul_div_assoc]
  have hsum : ∑ p, ‖c p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, c] using characterCoefficient_pair_norm_sum
      (markResidueUnit γ)
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hib := integral_norm_finset_linear_le (scalesMass X) univ c f (fun p _ => hf p)
  have hbound : (∫ u, ‖normalizedCorrelation (tauMarkTest R γ (-θ))
      (tauMarkTest R γ θ) 1 0 0 b u / (u : ℂ)‖ ∂scalesMass X) ≤ B * Real.log X := by
    calc
      _ = ∫ u, ‖∑ p, c p * f p u‖ ∂scalesMass X := by simp_rw [heq]
      _ ≤ ∑ p, ‖c p‖ * ∫ u, ‖f p u‖ ∂scalesMass X := hib
      _ ≤ ∑ p, ‖c p‖ * (B * Real.log X) := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [show (∫ u, ‖f p u‖ ∂scalesMass X) =
          logarithmicMean (fun u => ‖normalizedCorrelation
            (tauCharacterTest p.1 (-θ)) (tauCharacterTest p.2 θ) 1 0 0 b u‖) X *
              Real.log X from correlation_norm_integral_eq _ _ b hX]
        exact mul_le_mul_of_nonneg_right (hChar p.1 p.2) hlog.le
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [correlation_norm_integral_eq _ _ b hX] at hbound
  exact (mul_le_mul_iff_left₀ hlog).mp hbound

def highTauContribution (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (X u : ℝ) : ℂ :=
  highContribution (fun θ => tauMarkTest R γ (-θ)) (tauMarkTest R γ) X u

/-- The actual mark class satisfies the same integrated high-frequency
bound as each character pair. The norm sum 1 prevents a factor depending
on the number of characters. -/
theorem high_frequency_tau_tendsto (hImport : correlationImport)
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (fun X => logarithmicMean (fun u => ‖highTauContribution R γ X u‖) X)
      atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_import_tau_character hImport
  apply high_contribution_tendsto_of_import_bound
    (fun θ => tauMarkTest R γ (-θ)) (tauMarkTest R γ)
    (fun n => ((continuous_tauMarkTest R γ n).comp continuous_neg).measurable)
    (fun n => (continuous_tauMarkTest R γ n).measurable)
    (fun θ n => tauMarkTest_bound R γ (-θ) n)
    (fun θ n => tauMarkTest_bound R γ θ n) ha hC
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with X hX hX2
  intro θ hθ b hb
  have hb₁ : 1 ≤ b := (mem_Icc.mp hb).1
  have hb₂ : b ≤ H X := (mem_Icc.mp hb).2
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < b))
  have hbound : |((b : ℤ) : ℝ)| ≤ (H X : ℝ) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))] using
      (Nat.cast_le.mpr hb₂ : (b : ℝ) ≤ (H X : ℝ))
  exact tau_mark_correlation_log_le R γ θ (b : ℤ) (by linarith)
    (fun χ ψ => hX (2 ^ R) χ ψ θ hθ (b : ℤ) hb0 hbound)

#print axioms tau_mark_correlation_log_le
#print axioms high_frequency_tau_tendsto

end LambertDigits.Collision
