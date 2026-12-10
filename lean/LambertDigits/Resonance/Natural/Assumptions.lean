import LambertDigits.Correlation.Interface.PartiallyActive

/-! # Natural correlation contracts for resonant digit laws

The contract below records Hypothesis H_nat of final text  Section.
It is a proposition, not an axiom. Its fully active instance is proved in
`LambertDigits.Resonance.Natural.CorrelationInput` from the unchanged `LambertDigits.Correlation.Interface.FullyActiveCorrelationBound`.
No additional analytic assumption is introduced in this library.

Multiplicativity and the unit-disc bound are required only on positive
arguments. In particular, the value at zero is unrestricted and the
identically zero function on positive integers is permitted.
-/

noncomputable section

open scoped BigOperators Classical

namespace LambertDigits.Resonance.Natural

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the two prime prescriptions only up to the prefix endpoint `2 * Z`.
-/
def PrimePairOnPrefix (P₀ : Set ℕ) (A Z : ℝ)
    (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g₁ ∧
  LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g₂ ∧
  ∀ p : ℕ, p.Prime → LambertDigits.Correlation.Interface.lam Z ^ A < (p : ℝ) →
    (p : ℝ) ≤ 2 * Z →
      g₁ p = LambertDigits.Correlation.Interface.ePhase (if p ∈ P₀ then ϑ else 0) ∧
      g₂ p = LambertDigits.Correlation.Interface.ePhase (if p ∈ P₀ then -ϑ else 0)

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the uniform ordinary-prefix correlation contract. The threshold is chosen
before both functions, the frequency, and the shift.
-/
def CorrelationInputNat (P₀ : Set ℕ) (A : ℝ) : Prop :=
  1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ Z₀ : ℝ, Real.exp (Real.exp 1) ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z → ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
        PrimePairOnPrefix P₀ A Z g₁ g₂ ϑ →
        LambertDigits.Correlation.Interface.DistanceAtLeast
          ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam Z ^ (-(1 / 4 : ℝ))) ϑ →
        ∀ h : ℕ, 1 ≤ h → h ≤ ⌈2 * LambertDigits.Correlation.Interface.lam Z ^ (2 : ℕ)⌉₊ →
          (1 / Z) * ‖∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n‖ ≤
            ε / LambertDigits.Correlation.Interface.lam Z ^ (2 : ℕ)

end LambertDigits.Resonance.Natural
