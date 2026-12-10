import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PartialPrefixCorrelations

/-! Closed assembly of the literal 2X prime prescription in Theorem AS. -/
noncomputable section
namespace LambertDigits.Distribution
open LambertDigits.Correlation.Interface

/-- Paper: thm:AS (Theorem E.1), the closed partially active prefix theorem
with one absolute C for all 0<κ≤1, κ≠1/2 and the prime prescription only through 2X. -/
theorem theoremASPartialPrefixUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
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
  LambertDigits.Correlation.Construction.theoremASPartialPrefixUniform

/-- Paper: thm:AS (Theorem E.1), the polynomial modulus range for the prefix with prime values only through 2X; one absolute C precedes every density. -/
theorem theoremASPartialPrefixPolynomialUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ lam X ^ (25 : ℕ) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            (ℓ : ℝ)/X * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) :=
  LambertDigits.Correlation.Construction.theoremASPartialPrefixPolynomialUniform

/-- Paper: thm:AS (Theorem E.1), the polynomial modulus range for both intervals at every inner scale; one absolute C precedes every density. -/
theorem theoremASPartialPolynomialUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ lam X ^ (25 : ℕ) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              (ℓ : ℝ)/u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) ∧
              (ℓ : ℝ)/u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2*u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) :=
  LambertDigits.Correlation.Construction.theoremASPartialPolynomialUniform

#check @theoremASPartialPrefixUniform
#print axioms theoremASPartialPrefixUniform
#check @theoremASPartialPrefixPolynomialUniform
#print axioms theoremASPartialPrefixPolynomialUniform
#check @theoremASPartialPolynomialUniform
#print axioms theoremASPartialPolynomialUniform
end LambertDigits.Distribution
