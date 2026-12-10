import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfPrefixCorrelations
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelations
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedAnticoncentration

namespace LambertDigits.Distribution
open LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: lem:half-distance (Lemma E.15), both closed half-frequency distance bounds. -/
theorem halfPrimeDistance (κ : ℝ) (hκ : 0 < κ) : HalfPrimeDistance κ :=
  LambertDigits.Correlation.Construction.halfPrimeDistance κ hκ

/-- Paper: prop:half-import (Proposition E.16(ii)), the closed half-density correlation theorem. -/
theorem halfExponentialCorrelation :
    ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1 / 2) B →
        c₁ * Real.sqrt (lam X) ≤ halfMismatch P₀ A X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) ∧
              (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) :=
  LambertDigits.Correlation.Construction.halfExponentialCorrelation

#print axioms halfExponentialCorrelation

/-- Paper: prop:half-import (Proposition E.16(i)), the closed half-density correlation theorem. -/
theorem halfPolynomialCorrelation :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1 / 2) B →
        C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X → |(h₂ : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤ error X :=
  LambertDigits.Correlation.Construction.halfPolynomialCorrelation

#print axioms halfPolynomialCorrelation

#print axioms halfPrimeDistance
/-- Paper: prop:half-import (Proposition E.16(ii)), the closed prefix theorem with prime prescription only through 2X. -/
theorem halfExponentialPrefixCorrelation :
    ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
        c₁ * Real.sqrt (lam X) ≤ halfMismatch P₀ A X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            (ℓ : ℝ)/X * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) :=
  LambertDigits.Correlation.Construction.halfExponentialPrefixCorrelation

#print axioms halfExponentialPrefixCorrelation

/-- Paper: prop:half-import (Proposition E.16(i)), the closed prefix theorem with prime prescription only through 2X. -/
theorem halfPolynomialPrefixCorrelation :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
        C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X → |(h₂ : ℝ)| ≤ LambertDigits.Correlation.Construction.halfShiftRadius X →
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊X⌋₊‖ / X ≤ error X :=
  LambertDigits.Correlation.Construction.halfPolynomialPrefixCorrelation

#print axioms halfPolynomialPrefixCorrelation

end
end LambertDigits.Distribution
