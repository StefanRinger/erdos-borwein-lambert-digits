import LambertDigits.Foundations.Canonical.Binary.ProxyHighFrequency

/-!
# Actual logarithmic integrability of the divided high-frequency sums

The separate source gap and Fourier target are preserved. This supplies
the genuine Bochner integrability needed when adding the uniform low
frequency bound to the imported high-frequency estimate.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyHighFrequency
open LambertDigits.Collision FiniteEncoding ProgressionIntegrability

theorem highSum_div_integrable
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (W : ℕ) (ξ : ℤ) (S : Finset ℕ) (gap : ℕ → ℕ)
    {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => highSum g₁ g₂ W ξ X u S gap / (u : ℂ))
      (scalesMass X) := by
  let f : ℕ → ℝ → ℝ → ℂ := fun q θ u =>
    (highFactor X q θ * normalizedCorrelation (g₁ θ) (g₂ θ)
      W ξ 0 (gap q : ℤ) u) / (u : ℂ)
  have hf (q : ℕ) : Integrable (Function.uncurry (f q))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_fixed_prod g₁ g₂ h₁ h₂ hb₁ hb₂
      (highFactor X q) (high_factor_continuous X q).measurable
      (fun θ => (norm_high_factor X q θ).le.trans (high_weight_le_one X θ))
      W ξ 0 (gap q : ℤ) hX
  have hs := integrable_finsetSum S (fun q _ => (hf q).integral_prod_right)
  simpa only [f, Function.uncurry, integral_div, ← sum_div, highSum] using hs

theorem highSum_norm_div_integrable
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (W : ℕ) (ξ : ℤ) (S : Finset ℕ) (gap : ℕ → ℕ)
    {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => ‖highSum g₁ g₂ W ξ X u S gap‖ / u)
      (scalesMass X) := by
  apply (highSum_div_integrable g₁ g₂ h₁ h₂ hb₁ hb₂ W ξ S gap hX).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)) hu.1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

theorem finiteClasses_highSum_norm_div_integrable
    {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ)
    (S : Finset ℕ) (gap : ℕ → ℕ) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u =>
      ‖highSum (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
        W ξ X u S gap‖ / u) (scalesMass X) :=
  highSum_norm_div_integrable
    (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
    (fun n => ((continuous_codeMarkTest tags a₁ n).comp continuous_neg).measurable)
    (fun n => (continuous_codeMarkTest tags a₂ n).measurable)
    (fun θ n => codeMarkTest_bound tags a₁ (-θ) n)
    (fun θ n => codeMarkTest_bound tags a₂ θ n) W ξ S gap hX

#print axioms highSum_div_integrable
#print axioms finiteClasses_highSum_norm_div_integrable

end LambertDigits.Binary.ProxyHighFrequency
