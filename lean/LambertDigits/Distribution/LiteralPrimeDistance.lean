import LambertDigits.Partial.PrimeDistance
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockInput

/-! The closed literal distance half of Proposition, independently
of the longer correlation assembly.
-/
noncomputable section
open Filter LambertDigits.Correlation.Interface LambertDigits.Partial
open scoped Classical Topology BigOperators
namespace LambertDigits.Distribution

/-- Paper: prop:partial-import (Proposition C.1), literal distance constants, closed prime input.
-/
theorem partialPrimeDistanceFullCutoff :
    ∀ (κ : ℝ) (hκ : 0 < κ) (_hκ_one : κ ≤ 1) (hhalf : κ ≠ 1 / 2),
    FullCutoffPrimeDistance κ :=
  @LambertDigits.Partial.partialPrimeDistanceFullCutoff LambertDigits.Correlation.Construction.primeBlockInput

/-- Paper: prop:partial-import (Proposition C.1), literal distance constants, closed prime input.
-/
theorem partialPrimeDistanceHalfCutoff :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hκ_one : κ ≤ 1) (hhalf : κ ≠ 1 / 2),
    LambertDigits.Correlation.Interface.PartialPrimeDistance κ :=
  @LambertDigits.Partial.partialPrimeDistanceHalfCutoff LambertDigits.Correlation.Construction.primeBlockInput

/-- Paper: prop:partial-import (Proposition C.1), literal distance constants, closed prime input.
-/
theorem partialPrimeDistanceBothCutoffs :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ 1 / 2),
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
                (Real.log X ^ (1 / 125 : ℝ)) ((κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ))
                (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X))) :=
  @LambertDigits.Partial.partialPrimeDistanceBothCutoffs LambertDigits.Correlation.Construction.primeBlockInput

/-- Paper: prop:partial-import (Proposition C.1), literal distance constants, closed prime input.
-/
theorem partialPrimeDistanceInfimum :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hκone : κ ≤ 1) (hhalf : κ ≠ 1 / 2),
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) :=
  @LambertDigits.Partial.partialPrimeDistanceInfimum LambertDigits.Correlation.Construction.primeBlockInput

/-- Paper: prop:partial-import (Proposition C.1), no separate upper-density hypothesis.
-/
theorem partialPrimeDistanceInfimumPositiveDensity :
    ∀ (κ : ℝ) (hκ : 0 < κ) (hhalf : κ ≠ 1 / 2),
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          LambertDigits.Correlation.Interface.MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (θ : ℝ),
            LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g →
            LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ →
            (LambertDigits.Correlation.Interface.DistanceAtLeast (LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) ∧
            (LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
                LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ →
              (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
                LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))) :=
  @LambertDigits.Partial.partialPrimeDistanceInfimumPositiveDensity LambertDigits.Correlation.Construction.primeBlockInput

end LambertDigits.Distribution
