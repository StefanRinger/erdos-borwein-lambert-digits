

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationAssembly
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationPolynomial
import LambertDigits.Partial.HalfProgressionPolynomial
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoffStability

/-! Polynomial correlations with one fixed mismatch cutoff and every
    admissible prime-prescription cutoff. -/
namespace LambertDigits.Partial
open LambertDigits.Correlation.Construction LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16(i)), one absolute logarithmic
    mismatch constant and one uniform little-o error; the mismatch cutoff A'
    is fixed independently of the prime-prescription cutoff A. Every
    positive fixed progression modulus is admitted after its threshold;
    neither C_AS nor the raw error depends on that modulus. -/
theorem halfPolynomialProgressionCorrelationOfHalfDistance
    (hD : DistanceCriterion) (hHalf : HalfPrimeDistance (1 / 2)) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1 / 2) B →
        C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ halfShiftRadius X → |(h₂ : ℝ)| ≤ halfShiftRadius X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ / u ≤ error X ∧
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤ error X := by
  obtain ⟨C₀,hC₀,error,herr,hcorr⟩ :=
    polynomialProgressionCorrelationOfDistanceCriterion hD
  refine ⟨C₀+1,by linarith,error,herr,?_⟩
  intro A hA A' hA' B hB ℓ hℓ
  obtain ⟨Xc,hXc,hcorr⟩ := hcorr ℓ hℓ
  obtain ⟨Xh,hXh,hhalf⟩ := halfDistance_unified hHalf A hA B hB
  obtain ⟨Xa,ha⟩ := eventually_atTop.mp (halfMismatch_cutoff_eventually_bounded hA hA')
  obtain ⟨Xr,hr⟩ := eventually_atTop.mp (halfRoot_dominates_log C₀ hC₀)
  obtain ⟨Xl,hl⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_lam).eventually_ge_atTop
      (|Real.log (A'/A)|+1))
  refine ⟨max Xc (max Xh (max Xa (max Xr Xl))),hXc.trans (le_max_left _ _),?_⟩
  intro X hXX P₀ hP₀ hDelta g₁ g₂ θ hg₁ hg₂ hactive haway
  have hXcX := (le_max_left _ _).trans hXX
  have hrest := (le_max_right _ _).trans hXX
  have hXhX := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hXaX := (le_max_left _ _).trans hrest'
  have hrest'' := (le_max_right _ _).trans hrest'
  have hXrX := (le_max_left _ _).trans hrest''
  have hXlX := (le_max_right _ _).trans hrest''
  have hdist := hhalf X hXhX P₀ hP₀ g₁ θ hg₁ hactive haway
  have hcut := ha X hXaX P₀
  have hlog := hl X hXlX
  dsimp only [Function.comp_def] at hlog
  have hDeltaA : C₀ * Real.log (lam X) ≤ halfMismatch P₀ A X := by
    have habs := neg_le_abs (halfMismatch P₀ A X - halfMismatch P₀ A' X)
    nlinarith
  have hbudget : C₀ * Real.log (lam X) ≤
      min (Real.sqrt (lam X)/20) (halfMismatch P₀ A X) :=
    le_min (hr X hXrX) hDeltaA
  exact hcorr X hXcX g₁ g₂ hg₁ hg₂
    (distanceLowerBound_mono hdist le_rfl (sub_le_sub_right hbudget 1))

#print axioms halfPolynomialProgressionCorrelationOfHalfDistance
end
end LambertDigits.Partial
