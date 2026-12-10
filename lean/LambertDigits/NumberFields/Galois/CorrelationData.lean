import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.Resonance.ZeroBlocks.Definitions

/-! # Quantifiers of the partially active Proposition
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace LambertDigits.NumberFields.Galois

def partiallyActivePrimeValueHypothesis (P : Set ℕ) (A X : ℝ)
    (g : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  LambertDigits.Collision.OneBoundedMultiplicative g ∧
  (∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
    (p : ℝ) ≤ X ^ (2 : ℕ) →
      g p = if p ∈ P then LambertDigits.Collision.ePhase ϑ else 1) ∧
  LambertDigits.Collision.distanceOfIntegers ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ

/-- The exact constant κ/2 in (3.95); the threshold may depend on P and A. -/
def partiallyActivePrimeDistance (P : Set ℕ) (κ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ (g : ℕ → ℂ) (ϑ : ℝ),
      partiallyActivePrimeValueHypothesis P A X g ϑ →
      (κ / 2) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)

/-- (3.57), with the constants chosen BEFORE the active set.
Thus a and C depend only on κ and the fixed literature constants. -/
def partiallyActiveCorrelationImport (κ : ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ P : Set ℕ, LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ →
      ∀ A : ℝ, 1 ≤ A →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →
          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            partiallyActivePrimeValueHypothesis P A X g₁ ϑ →
            LambertDigits.Collision.OneBoundedMultiplicative g₂ →
            ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
              (W : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
              |(b : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
              |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
              |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
              h₁ ≠ h₂ →
              LambertDigits.Collision.logarithmicMean
                (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ W b h₁ h₂ u‖) X ≤
                  C * Real.exp (-a * Real.sqrt (LambertDigits.Collision.lambda X))

end LambertDigits.NumberFields.Galois
