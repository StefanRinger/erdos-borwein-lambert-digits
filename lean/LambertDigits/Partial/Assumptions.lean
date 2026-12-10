import LambertDigits.Correlation.Interface.PartiallyActive
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions

/-! # Named correlation sources and literal short-gap contracts

The source propositions below are exact re-expressions of the already closed
AS prefix and the corresponding statement(i) statements. They are parameters until their assembly
files discharge them. No source proposition is declared as an axiom.
-/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped BigOperators Classical Topology
namespace LambertDigits.Partial

/-- Paper: prop:half-import (Proposition E.16(i)), the exact rounded gap range. -/
def shortGapRadius (X : ℝ) : ℝ := (⌈2 * lam X ^ (2 : ℕ)⌉₊ : ℝ)

/-- Paper: thm:AS (Theorem E.1), the literal prime prescription through `2X`. -/
def PrimeValuesOnPrefix (P₀ : Set ℕ) (A X : ℝ) (g : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → lam X ^ A < (p : ℝ) → (p : ℝ) ≤ 2 * X →
    g p = ePhase (if p ∈ P₀ then θ else 0)

/-- Paper: thm:AS (Theorem E.1), exact source contract of the closed
partially active prefix theorem, with an absolute constant before `κ`. -/
def PartialPrefixCorrelationSource : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
    ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
      ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
        PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
        PrimeValuesOnPrefix P₀ A X g₁ θ →
        DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
        ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
          (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          (ℓ : ℝ)/X * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤
            C * Real.exp (-(a * Real.sqrt (lam X)))

/-- Paper: prop:half-import (Proposition E.16(i)), exact inner-scale source
contract, retaining independent prime and mismatch cutoffs. -/
def HalfPolynomialCorrelationSource : Prop :=
  ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
    Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
    ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
      C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
      ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
        PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
        PartialPrimeValues P₀ A X g₁ θ →
        DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
        ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
          ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X

/-- Paper: prop:half-import (Proposition E.16(i)), exact prefix source
contract with the prime prescription only through `2X`. -/
def HalfPolynomialPrefixSource : Prop :=
  ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
    Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
    ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
      C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
      ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
        PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
        PrimeValuesOnPrefix P₀ A X g₁ θ →
        DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
        ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
          ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊X⌋₊‖ / X ≤ error X

/-- Paper: thm:res-partial (Theorem 3.19(ii)), a common error on every
inner scale, with no prime restriction on the second multiplicative factor.
-/
def InnerCorrelationBound (error : ℝ → ℝ) (P₀ : Set ℕ) (A X : ℝ) : Prop :=
  ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
    PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
    PartialPrimeValues P₀ A X g₁ θ →
    DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
    ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
      |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
      ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
        ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
        ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the common prefix error
with only the literal `2X` prime prescription.
-/
def PrefixCorrelationBound (error : ℝ → ℝ) (P₀ : Set ℕ) (A X : ℝ) : Prop :=
  ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
    PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
    PrimeValuesOnPrefix P₀ A X g₁ θ →
    DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
    ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
      |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
      ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊X⌋₊‖ / X ≤ error X

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual uniformly
vanishing high-frequency sum for each fixed periodic binary source test.
The operator is a parameter so this interface introduces no model imports.
-/
def UniformHighFrequencyInput (high : (ℕ → ℝ) → ℝ → ℝ → ℂ) : Prop :=
  ∀ Q : ℕ, 0 < Q → ∀ f : ℕ → ℝ, Function.Periodic f Q →
    (∀ n, f n = 0 ∨ f n = 1) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
        ‖high f X u‖ ≤ ε

end LambertDigits.Partial
