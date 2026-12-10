import LambertDigits.Collision.CorrelationRegularity

/-!
# Integrability on the fixed frequency and scale windows

The outer parameter `X` remains fixed throughout this module.
These theorems supply the Fubini hypotheses for paper 2476–2485.
-/

noncomputable section
open MeasureTheory

namespace LambertDigits.Collision

def frequencyMass : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
def scalesMass (X : ℝ) : Measure ℝ := volume.restrict (Set.Icc (Real.sqrt X) X)

instance : IsFiniteMeasure frequencyMass := by unfold frequencyMass; infer_instance
instance (X : ℝ) : IsFiniteMeasure (scalesMass X) := by unfold scalesMass; infer_instance

theorem frequency_mass_real_univ : frequencyMass.real Set.univ = 1 := by
  norm_num [frequencyMass, Measure.real, Real.volume_Icc]

theorem integrable_weighted_correlation_prod
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n : ℕ, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n : ℕ, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (a : ℝ → ℂ) (ha : Measurable a) (hba : ∀ θ, ‖a θ‖ ≤ 1)
    (b h₁' h₂' : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun p : ℝ × ℝ =>
      (a p.1 * normalizedCorrelation (g₁ p.1) (g₂ p.1) 1 b h₁' h₂' p.2) /
        (p.2 : ℂ)) (frequencyMass.prod (scalesMass X)) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      (a p.1 * normalizedCorrelation (g₁ p.1) (g₂ p.1) 1 b h₁' h₂' p.2) /
        (p.2 : ℂ)) :=
    ((ha.comp measurable_fst).mul
      (measurable_normalized_correlation g₁ g₂ h₁ h₂ 1 b h₁' h₂')).div
        (Complex.measurable_ofReal.comp measurable_snd)
  apply Integrable.of_bound hm.aestronglyMeasurable (⌊2 * X⌋₊ : ℝ)
  change ∀ᵐ p ∂((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
      (volume.restrict (Set.Icc (Real.sqrt X) X))), _
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hu : 1 ≤ p.2 := (Real.one_le_sqrt.mpr hX).trans hp.2.1
  have hu0 : 0 < p.2 := lt_of_lt_of_le zero_lt_one hu
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  calc
    ‖a p.1‖ * ‖normalizedCorrelation (g₁ p.1) (g₂ p.1) 1 b h₁' h₂' p.2‖ / p.2
        ≤ ‖normalizedCorrelation (g₁ p.1) (g₂ p.1) 1 b h₁' h₂' p.2‖ / p.2 := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hba p.1) (norm_nonneg _)
    _ ≤ (⌊2 * X⌋₊ : ℝ) / p.2 := by
      exact div_le_div_of_nonneg_right
        (norm_normalized_correlation_w1_le _ _ (hb₁ p.1) (hb₂ p.1) b h₁' h₂' hu hp.2.2) hu0.le
    _ ≤ (⌊2 * X⌋₊ : ℝ) := div_le_self (Nat.cast_nonneg _) hu

theorem integrable_normalized_correlation_div
    (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    (b h₁' h₂' : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u : ℝ =>
      normalizedCorrelation g₁ g₂ 1 b h₁' h₂' u / (u : ℂ)) (scalesMass X) := by
  have hm : Measurable (fun u : ℝ =>
      normalizedCorrelation g₁ g₂ 1 b h₁' h₂' u / (u : ℂ)) := by
    exact ((measurable_normalized_correlation (fun _ => g₁) (fun _ => g₂)
      (fun _ => measurable_const) (fun _ => measurable_const) 1 b h₁' h₂').comp
        ((measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))).prodMk
          measurable_id)).div Complex.measurable_ofReal
  apply Integrable.of_bound hm.aestronglyMeasurable (⌊2 * X⌋₊ : ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu.1
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  exact (div_le_div_of_nonneg_right
    (norm_normalized_correlation_w1_le g₁ g₂ h₁ h₂ b h₁' h₂' hu1 hu.2) hu0.le).trans
      (div_le_self (Nat.cast_nonneg _) hu1)

end LambertDigits.Collision
