import LambertDigits.Collision.CorrelationIntegrability

/-!
# Fixed progression versions of the existing correlation integrability lemmas

The original API specializes these elementary finite-window estimates to
`W = 1`. Finite labels also contain a source residue; the genuine correlation
import allows that progression. The explicit harmless bound below retains W.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace LambertDigits.Binary.ProgressionIntegrability
open LambertDigits.Collision

theorem norm_normalized_correlation_fixed_le (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    (W : ℕ) (b h₁' h₂' : ℤ) {u X : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    ‖normalizedCorrelation g₁ g₂ W b h₁' h₂' u‖ ≤
      (W : ℝ) * (⌊2 * X⌋₊ : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hc : (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card ≤ ⌊2 * X⌋₊ := by
    rw [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (Nat.floor_mono (by linarith))
  calc
    _ ≤ (W : ℝ) / u * ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) :=
      norm_normalized_correlation_le g₁ g₂ h₁ h₂ W b h₁' h₂' hu0
    _ ≤ (W : ℝ) * ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) hu) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

theorem integrable_weighted_correlation_fixed_prod
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n : ℕ, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n : ℕ, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (a : ℝ → ℂ) (ha : Measurable a) (hba : ∀ θ, ‖a θ‖ ≤ 1)
    (W : ℕ) (b h₁' h₂' : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun p : ℝ × ℝ =>
      (a p.1 * normalizedCorrelation (g₁ p.1) (g₂ p.1) W b h₁' h₂' p.2) /
        (p.2 : ℂ)) (frequencyMass.prod (scalesMass X)) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      (a p.1 * normalizedCorrelation (g₁ p.1) (g₂ p.1) W b h₁' h₂' p.2) /
        (p.2 : ℂ)) :=
    ((ha.comp measurable_fst).mul
      (measurable_normalized_correlation g₁ g₂ h₁ h₂ W b h₁' h₂')).div
        (Complex.measurable_ofReal.comp measurable_snd)
  apply Integrable.of_bound hm.aestronglyMeasurable ((W : ℝ) * (⌊2 * X⌋₊ : ℝ))
  change ∀ᵐ p ∂((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
      (volume.restrict (Set.Icc (Real.sqrt X) X))), _
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hu : 1 ≤ p.2 := (Real.one_le_sqrt.mpr hX).trans hp.2.1
  have hu0 : 0 < p.2 := lt_of_lt_of_le zero_lt_one hu
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  calc
    _ ≤ ‖normalizedCorrelation (g₁ p.1) (g₂ p.1) W b h₁' h₂' p.2‖ / p.2 := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hba p.1) (norm_nonneg _)
    _ ≤ ((W : ℝ) * (⌊2 * X⌋₊ : ℝ)) / p.2 :=
      div_le_div_of_nonneg_right
        (norm_normalized_correlation_fixed_le _ _ (hb₁ p.1) (hb₂ p.1)
          W b h₁' h₂' hu hp.2.2) hu0.le
    _ ≤ _ := div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu

theorem integrable_normalized_correlation_fixed_div
    (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    (W : ℕ) (b h₁' h₂' : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u : ℝ =>
      normalizedCorrelation g₁ g₂ W b h₁' h₂' u / (u : ℂ)) (scalesMass X) := by
  have hm : Measurable (fun u : ℝ =>
      normalizedCorrelation g₁ g₂ W b h₁' h₂' u / (u : ℂ)) := by
    exact ((measurable_normalized_correlation (fun _ => g₁) (fun _ => g₂)
      (fun _ => measurable_const) (fun _ => measurable_const) W b h₁' h₂').comp
        ((measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))).prodMk
          measurable_id)).div Complex.measurable_ofReal
  apply Integrable.of_bound hm.aestronglyMeasurable ((W : ℝ) * (⌊2 * X⌋₊ : ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu.1
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  exact (div_le_div_of_nonneg_right
    (norm_normalized_correlation_fixed_le g₁ g₂ h₁ h₂ W b h₁' h₂' hu1 hu.2) hu0.le).trans
      (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu1)

theorem correlation_fixed_norm_integral_eq (g₁ g₂ : ℕ → ℂ) (W : ℕ) (ξ h₁ h₂ : ℤ)
    {X : ℝ} (hX : 1 < X) :
    (∫ u, ‖normalizedCorrelation g₁ g₂ W ξ h₁ h₂ u / (u : ℂ)‖ ∂scalesMass X) =
      logarithmicMean (fun u => ‖normalizedCorrelation g₁ g₂ W ξ h₁ h₂ u‖) X *
        Real.log X := by
  rw [logarithmicMean, div_mul_cancel₀ _ (Real.log_pos hX).ne']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
  simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

#print axioms integrable_weighted_correlation_fixed_prod
#print axioms correlation_fixed_norm_integral_eq

end LambertDigits.Binary.ProgressionIntegrability
