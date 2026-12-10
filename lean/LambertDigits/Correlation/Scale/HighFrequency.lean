import LambertDigits.Correlation.Scale.CorrelationIntegral
import LambertDigits.Correlation.Scale.SignedFrequencySum
import LambertDigits.Foundations.Canonical.Collision.MarkedImport

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical Topology

namespace LambertDigits.Correlation.Scale
set_option backward.isDefEq.respectTransparency false

private theorem correlation_eq_dyadic (g₁ g₂ : ℕ → ℂ) (h : ℕ) (u : ℝ) :
    normalizedCorrelation g₂ g₁ 1 0 0 (h : ℤ) u =
      LambertDigits.Correlation.Logarithmic.dyadicMean (fun n => g₂ n * g₁ (n + h)) u := by
  rw [normalized_correlation_w1]
  unfold LambertDigits.Correlation.Logarithmic.dyadicMean
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by
    have h := (mem_Ioc.mp hn).1
    omega
  rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
    integer_valued_extension_nat (by omega : 0 < n + h)]

private theorem high_contribution_integral_le
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n)) (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    {X U V B : ℝ} (hX : 1 ≤ X) (hl : 0 < lambda X) (hU : Real.sqrt X ≤ U) (hV : V ≤ X)
    (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ b ∈ Icc 1 (H X),
        ‖∫ u in Set.Icc U V, normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u / (u : ℂ)‖ ≤ B) :
    ‖∫ u in Set.Icc U V, highContribution g₁ g₂ X u / (u : ℂ)‖ ≤ (H X : ℝ) * B := by
  let ν := volume.restrict (Set.Icc U V)
  let f (b : ℕ) (θ u : ℝ) :=
    (highFactor X b θ * normalizedCorrelation (g₁ θ) (g₂ θ) 1 0 0 (b : ℤ) u) / (u : ℂ)
  have hν : ν ≤ scalesMass X := Measure.restrict_mono (Set.Icc_subset_Icc hU hV) le_rfl
  have hf (b : ℕ) : Integrable (Function.uncurry (f b)) (frequencyMass.prod ν) :=
    (integrable_weighted_correlation_prod g₁ g₂ h₁ h₂ hb₁ hb₂
      (highFactor X b) (high_factor_continuous X b).measurable
      (fun θ => (norm_high_factor X b θ).le.trans (high_weight_le_one X θ))
      0 0 (b : ℤ) hX).mono_measure (Measure.prod_mono le_rfl hν)
  have hs (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ‖∫ u, ∫ θ, f b θ u ∂frequencyMass ∂ν‖ ≤ B := by
    apply norm_iterated_integral_le (hf b) frequency_mass_real_univ
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with θ hθ
    simp only [f, mul_div_assoc, integral_const_mul, norm_mul, norm_high_factor]
    by_cases hz : highWeight X θ = 0
    · simpa only [hz, zero_mul] using hB
    · have hd := high_weight_support hl (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      exact mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X θ) |>.trans
        (hCorr θ hd b hb)
  have heq : (∫ u in Set.Icc U V, highContribution g₁ g₂ X u / (u : ℂ)) =
      ∑ b ∈ Icc 1 (H X), ∫ u, ∫ θ, f b θ u ∂frequencyMass ∂ν := by
    rw [← integral_finsetSum (Icc 1 (H X))
      (f := fun b u => ∫ θ, f b θ u ∂frequencyMass)
      (fun b _ => (hf b).integral_prod_right)]
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [highContribution, f, integral_div, sum_div]
  rw [heq]
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hs)

private theorem mark_correlation_integral_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (θ : ℝ) (b : ℕ) {X U V B : ℝ} (hX : 1 ≤ X) (hU : Real.sqrt X ≤ U) (hV : V ≤ X)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (2 ^ R),
      ‖∫ u in Set.Icc U V, normalizedCorrelation (tauCharacterTest χ (-θ))
        (tauCharacterTest ψ θ) 1 0 0 (b : ℤ) u / (u : ℂ)‖ ≤ B) :
    ‖∫ u in Set.Icc U V, normalizedCorrelation (tauMarkTest R γ (-θ))
        (tauMarkTest R γ θ) 1 0 0 (b : ℤ) u / (u : ℂ)‖ ≤ B := by
  let c (p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R)) :=
    characterCoefficient (markResidueUnit γ) p.1 * characterCoefficient (markResidueUnit γ) p.2
  let f (p : DirichletCharacter ℂ (2 ^ R) × DirichletCharacter ℂ (2 ^ R)) (u : ℝ) :=
    normalizedCorrelation (tauCharacterTest p.1 (-θ)) (tauCharacterTest p.2 θ)
      1 0 0 (b : ℤ) u / (u : ℂ)
  have hf p : IntegrableOn (f p) (Set.Icc U V) :=
    (integrable_normalized_correlation_div _ _
      (tauCharacterTest_oneBoundedMultiplicative p.1 (-θ)).1
      (tauCharacterTest_oneBoundedMultiplicative p.2 θ).1 0 0 (b : ℤ) hX).mono_measure
        (Measure.restrict_mono (Set.Icc_subset_Icc hU hV) le_rfl)
  have heq (u : ℝ) : normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
      1 0 0 (b : ℤ) u / (u : ℂ) = ∑ p, c p * f p u := by
    rw [tau_mark_correlation_expansion]
    simp only [Fintype.sum_prod_type, c, f, sum_div, mul_div_assoc]
  have hsum : ∑ p, ‖c p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, c] using characterCoefficient_pair_norm_sum (markResidueUnit γ)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun p _ => (hf p).const_mul _)]
  simp only [integral_const_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p, ‖c p‖ * B := sum_le_sum fun p _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hChar p.1 p.2) (norm_nonneg _)
    _ = B := by rw [← sum_mul, hsum, one_mul]

theorem minus_high_frequency_signed (hH : LambertDigits.Correlation.Logarithmic.hStar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ U V : ℝ, Real.sqrt X ≤ U → U ≤ V → V ≤ X →
      ‖∫ u in Set.Icc U V, highOmegaContribution X u / (u : ℂ)‖ ≤ ε * Real.log X := by
  filter_upwards [signed_correlation_integral hH (show 0 < ε / 2 by positivity),
    eventually_H_le_two_sq, lambda_tendsto.eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℝ)] with X hCorr hHsize hl hX
  intro U V hU hUV hV
  refine (high_contribution_integral_le (fun θ => omegaTest (-θ)) omegaTest
    (fun n => ((continuous_omegaTest_frequency n).comp continuous_neg).measurable)
    (fun n => (continuous_omegaTest_frequency n).measurable)
    (fun θ n => (omegaTest_oneBoundedMultiplicative (-θ)).1 n)
    (fun θ n => (omegaTest_oneBoundedMultiplicative θ).1 n)
    (by linarith) hl hU hV (B := ((ε / 2) / (lambda X) ^ 2) * Real.log X)
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) ?_).trans ?_
  · intro θ hθ b hb
    simp_rw [correlation_eq_dyadic]
    exact hCorr U V hU hUV hV (omegaTest θ) (omegaTest (-θ)) θ
      (omegaTest_oneBoundedMultiplicative θ) (omegaTest_oneBoundedMultiplicative (-θ))
      (fun p hp _ => ⟨omegaTest_prime θ hp, omegaTest_prime (-θ) hp⟩) hθ b
      (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
  · calc
      _ ≤ (2 * (lambda X) ^ 2) * (((ε / 2) / (lambda X) ^ 2) * Real.log X) :=
        mul_le_mul_of_nonneg_right hHsize (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = _ := by field_simp [hl.ne']

theorem tau_high_frequency_signed (hH : LambertDigits.Correlation.Logarithmic.hStar) (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ U V : ℝ, Real.sqrt X ≤ U → U ≤ V → V ≤ X →
      ‖∫ u in Set.Icc U V, highTauContribution R γ X u / (u : ℂ)‖ ≤ ε * Real.log X := by
  filter_upwards [signed_correlation_integral hH (show 0 < ε / 2 by positivity),
    eventually_H_le_two_sq, lambda_tendsto.eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℝ)] with X hCorr hHsize hl hX
  intro U V hU hUV hV
  refine (high_contribution_integral_le (fun θ => tauMarkTest R γ (-θ)) (tauMarkTest R γ)
    (fun n => ((continuous_tauMarkTest R γ n).comp continuous_neg).measurable)
    (fun n => (continuous_tauMarkTest R γ n).measurable)
    (fun θ n => tauMarkTest_bound R γ (-θ) n) (fun θ n => tauMarkTest_bound R γ θ n)
    (by linarith) hl hU hV (B := ((ε / 2) / (lambda X) ^ 2) * Real.log X)
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) ?_).trans ?_
  · intro θ hθ b hb
    apply mark_correlation_integral_le R γ θ b (X := X) (by linarith) hU hV
    intro χ ψ
    simp_rw [correlation_eq_dyadic]
    exact hCorr U V hU hUV hV (tauCharacterTest ψ θ) (tauCharacterTest χ (-θ)) θ
      (tauCharacterTest_oneBoundedMultiplicative ψ θ)
      (tauCharacterTest_oneBoundedMultiplicative χ (-θ))
      (fun p hp _ => ⟨tauCharacterTest_prime ψ θ hp, tauCharacterTest_prime χ (-θ) hp⟩) hθ b
      (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
  · calc
      _ ≤ (2 * (lambda X) ^ 2) * (((ε / 2) / (lambda X) ^ 2) * Real.log X) :=
        mul_le_mul_of_nonneg_right hHsize (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = _ := by field_simp [hl.ne']

#check @minus_high_frequency_signed
#check @tau_high_frequency_signed
#print axioms minus_high_frequency_signed
#print axioms tau_high_frequency_signed
#print axioms correlation_eq_dyadic
#print axioms high_contribution_integral_le
#print axioms mark_correlation_integral_le
end LambertDigits.Correlation.Scale
