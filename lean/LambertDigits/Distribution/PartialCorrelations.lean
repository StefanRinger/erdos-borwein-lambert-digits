import LambertDigits.Partial.CorrelationInput
import LambertDigits.Partial.NaturalCorrelation
import LambertDigits.Partial.PhaseCorrelations
import LambertDigits.Distribution.PartiallyActive
import LambertDigits.Distribution.PartialPrefixCases
import LambertDigits.Distribution.HalfCases

/-! # Closed asymmetric correlation inputs for partial activity -/
noncomputable section
open Filter LambertDigits.Correlation.Interface LambertDigits.Partial
open scoped Classical Topology BigOperators
namespace LambertDigits.Distribution

/-- Paper: thm:AS (Theorem E.1).
-/
theorem partialPrefixCorrelationSource : PartialPrefixCorrelationSource :=
  theoremASPartialPrefixUniform

/-- Paper: prop:half-import (Proposition E.16(i)).
-/
theorem halfPolynomialCorrelationSource : HalfPolynomialCorrelationSource :=
  halfPolynomialCorrelation

/-- Paper: prop:half-import (Proposition E.16(i)).
-/
theorem halfPolynomialPrefixSource : HalfPolynomialPrefixSource :=
  halfPolynomialPrefixCorrelation

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem partialInnerCorrelationDecay :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ (1/2 : ℝ)),
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
            InnerCorrelationBound error P₀ A X :=
  @LambertDigits.Partial.partialInnerCorrelationDecay theoremASPartialUniform

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem partialPrefixCorrelationDecay :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ (1/2 : ℝ)),
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
            PrefixCorrelationBound error P₀ A X :=
  @LambertDigits.Partial.partialPrefixCorrelationDecay partialPrefixCorrelationSource

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem halfInnerCorrelationDecay :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
            C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
            InnerCorrelationBound error P₀ A X :=
  @LambertDigits.Partial.halfInnerCorrelationDecay halfPolynomialCorrelationSource

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem halfPrefixCorrelationDecay :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
            C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
            PrefixCorrelationBound error P₀ A X :=
  @LambertDigits.Partial.halfPrefixCorrelationDecay halfPolynomialPrefixSource

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem partialNaturalCorrelationInput :
    ∀ {P₀ : Set ℕ} {κ B : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (hhalf : κ ≠ (1/2 : ℝ)) (hB : 1 ≤ B) (hM : MertensDensity P₀ κ B),
    ∀ A : ℝ, LambertDigits.Resonance.Natural.CorrelationInputNat P₀ A :=
  @LambertDigits.Partial.partialNaturalCorrelationInput partialPrefixCorrelationSource

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem halfNaturalCorrelationInput :
    ∃ C_AS : ℝ, 0 < C_AS ∧
      ∀ (P₀ : Set ℕ) (A' B : ℝ), 1 ≤ A' → 1 ≤ B →
        MertensDensity P₀ (1/2) B →
        (∀ᶠ X : ℝ in atTop, C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X) →
        ∀ A : ℝ, LambertDigits.Resonance.Natural.CorrelationInputNat P₀ A :=
  @LambertDigits.Partial.halfNaturalCorrelationInput halfPolynomialPrefixSource

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem partialPhaseCorrelationDecay :
    ∀ (hhalf : d.factors.κ₀ ≠ (1/2 : ℝ)),
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ R : ℕ, ∀ χ : DirichletCharacter ℂ (c ^ R),
          ∀ (θ : ℝ) (g : ℕ → ℂ), PositiveBoundedMultiplicative g →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t) →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
              ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X :=
  @LambertDigits.Partial.partialPhaseCorrelationDecay c t d theoremASPartialUniform

/-- Paper: thm:res-partial (Theorem 3.19(ii)), closed correlation input.
-/
theorem halfPhaseCorrelationDecay :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
        d.factors.κ₀ = (1/2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X →
            ∀ R : ℕ, ∀ χ : DirichletCharacter ℂ (c ^ R),
              ∀ (θ : ℝ) (g : ℕ → ℂ), PositiveBoundedMultiplicative g →
              DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t) →
              ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
                |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
                ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
                  ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
                  ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X :=
  @LambertDigits.Partial.halfPhaseCorrelationDecay halfPolynomialCorrelationSource

end LambertDigits.Distribution
