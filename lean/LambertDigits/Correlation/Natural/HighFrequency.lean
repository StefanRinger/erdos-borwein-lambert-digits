import LambertDigits.Correlation.Natural.ASApplication
import LambertDigits.Foundations.Canonical.Collision.MarkedImport

/-!
# High frequencies at every real scale

The modulus is estimated at the fixed inner scale. Frequency mass
and the absolute coefficient sum of the character expansion are each one.
No scale set of full logarithmic density is selected.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical Topology

namespace LambertDigits.Correlation.Natural

/-- The pointwise version of the existing high-frequency estimate. -/
theorem high_contribution_pointwise_le (g₁ g₂ : ℝ → ℕ → ℂ)
    {X u B : ℝ} (hl : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ b ∈ Icc 1 (H X),
        ‖normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u‖ ≤ B) :
    ‖highContribution g₁ g₂ X u‖ ≤ (H X : ℝ) * B := by
  have hb (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ‖∫ θ, highFactor X b θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u ∂frequencyMass‖ ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun θ => highFactor X b θ *
        normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u) (C := B)
    rw [frequency_mass_real_univ, mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with θ hθ
    rw [norm_mul, norm_high_factor]
    by_cases hz : highWeight X θ = 0
    · simpa only [hz, zero_mul] using hB
    · have hd := high_weight_support hl (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X θ)).trans
        (hCorr θ hd b hb)
  unfold highContribution
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

/-- The finite mark expansion costs no factor even pointwise. -/
theorem tau_mark_correlation_pointwise_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (θ : ℝ) (b : ℤ) (u B : ℝ)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (2 ^ R),
      ‖normalizedCorrelation (tauCharacterTest χ (-θ))
        (tauCharacterTest ψ θ) 1 0 0 b u‖ ≤ B) :
    ‖normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
      1 0 0 b u‖ ≤ B := by
  let c (p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R)) :=
    characterCoefficient (markResidueUnit γ) p.1 * characterCoefficient (markResidueUnit γ) p.2
  let f (p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R)) :=
    normalizedCorrelation (tauCharacterTest p.1 (-θ)) (tauCharacterTest p.2 θ) 1 0 0 b u
  have heq : normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
      1 0 0 b u = ∑ p, c p * f p := by
    rw [tau_mark_correlation_expansion]
    simp only [Fintype.sum_prod_type, c, f]
  have hsum : ∑ p, ‖c p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, c] using characterCoefficient_pair_norm_sum (markResidueUnit γ)
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p, ‖c p‖ * B := sum_le_sum fun p _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hChar p.1 p.2) (norm_nonneg _)
    _ = B := by rw [← sum_mul, hsum, one_mul]

/-- Simultaneous vanishing throughout the entire source window. -/
theorem minus_high_frequency_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖highOmegaContribution X u‖ ≤ ε := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_omega_from_theorem_as hAS
  have hlim : Tendsto (fun X => (H X : ℝ) * (C * Real.exp (-a * Real.sqrt (lambda X))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hc, lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hl hsmall
  intro u hu huX
  refine (high_contribution_pointwise_le (fun θ => omegaTest (-θ)) omegaTest
    hl (mul_nonneg hC.le (Real.exp_pos _).le) ?_).trans hsmall
  intro θ hθ b hb
  obtain ⟨hb1, hbH⟩ := mem_Icc.mp hb
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbound : |((b : ℤ) : ℝ)| ≤ H X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hbH : (b : ℝ) ≤ H X)
  exact hX θ hθ b hb0 hbound u hu huX

/-- The same for every fixed mark resolution and mark class. -/
theorem tau_high_frequency_uniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖highTauContribution R γ X u‖ ≤ ε := by
  obtain ⟨a, C, ha, hC, hc⟩ := correlation_tau_character_from_theorem_as hAS
  have hlim : Tendsto (fun X => (H X : ℝ) * (C * Real.exp (-a * Real.sqrt (lambda X))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hc, lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hl hsmall
  intro u hu huX
  refine (high_contribution_pointwise_le (fun θ => tauMarkTest R γ (-θ)) (tauMarkTest R γ)
    hl (mul_nonneg hC.le (Real.exp_pos _).le) ?_).trans hsmall
  intro θ hθ b hb
  apply tau_mark_correlation_pointwise_le R γ θ b u
  intro χ ψ
  obtain ⟨hb1, hbH⟩ := mem_Icc.mp hb
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbound : |((b : ℤ) : ℝ)| ≤ H X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hbH : (b : ℝ) ≤ H X)
  exact hX (2 ^ R) χ ψ θ hθ b hb0 hbound u hu huX

#print axioms high_contribution_pointwise_le
#print axioms tau_mark_correlation_pointwise_le
#print axioms minus_high_frequency_uniform
#print axioms tau_high_frequency_uniform

end LambertDigits.Correlation.Natural
