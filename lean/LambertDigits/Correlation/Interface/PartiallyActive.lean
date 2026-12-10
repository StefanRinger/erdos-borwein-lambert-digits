import LambertDigits.Correlation.Interface.Basic

/-! # Partially active prime data and the free distance criterion

The definitions are used in the correlation estimates of
Theorem E.1 and Proposition E.12.

This file contains definitions only. The existing LambertDigits.Correlation.Interface.Basic is unchanged.
-/

noncomputable section

open scoped BigOperators Classical

namespace LambertDigits.Correlation.Interface

/-- Paper: prop:AS-distance (Proposition E.12), positive-domain convention. -/
def PositiveBoundedMultiplicative (g : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) ∧
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
    g (m * n) = g m * g n

/-- Paper: thm:AS (Theorem E.1), active prime prescription. -/
def PartialPrimeValues (P₀ : Set ℕ) (A X : ℝ)
    (g : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → lam X ^ A < (p : ℝ) →
    (p : ℝ) ≤ X ^ (2 : ℕ) →
      g p = ePhase (if p ∈ P₀ then ϑ else 0)

/-- Paper: thm:AS (Theorem E.1), active reciprocal-prime mass. -/
def activePrimeReciprocalSum (P₀ : Set ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ p ∈ P₀), (1 : ℝ) / (p : ℝ)

/-- Paper: thm:AS (Theorem E.1), bounded Mertens error on every y ≥ 3. -/
def MertensDensity (P₀ : Set ℕ) (κ B : ℝ) : Prop :=
  (∀ p : ℕ, p ∈ P₀ → p.Prime) ∧
  ∀ y : ℝ, 3 ≤ y →
    |activePrimeReciprocalSum P₀ y - κ * Real.log (Real.log y)| ≤ B

/-- Paper: prop:AS-distance (Proposition E.12), pointwise distance form. -/
def DistanceLowerBound (g : ℕ → ℂ) (R Q M : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ R →
      M ≤ distQ g χ t R

/-- Paper: thm:AS (Theorem E.1), with the common constant C exposed. -/
def PartialCorrelationBound (C κ : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
          MertensDensity P₀ κ B →
          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            PositiveBoundedMultiplicative g₁ →
            PositiveBoundedMultiplicative g₂ →
            PartialPrimeValues P₀ A X g₁ ϑ →
            DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) ϑ →
            ∀ (b h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
              (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
              |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
              |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
              ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
                (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ 0 ⌊u⌋₊‖ ≤
                    C * Real.exp (-(a * Real.sqrt (lam X))) ∧
                (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
                    C * Real.exp (-(a * Real.sqrt (lam X)))

/-- Paper: thm:AS (Theorem E.1), one fixed density parameter. -/
def TheoremASPartial (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ PartialCorrelationBound C κ

/-- Paper: thm:AS (Theorem E.1), one absolute C for the full family. -/
def TheoremASPartialUniform : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1 / 2 : ℝ) →
      PartialCorrelationBound C κ

/-- Paper: prop:AS-distance (Proposition E.12). -/
def DistanceCriterion : Prop :=
  ∃ (A₀ : ℕ) (τ C L₀ : ℝ),
    1000 ≤ A₀ ∧ 0 < τ ∧ τ ≤ (1 / 100 : ℝ) ∧ 0 < C ∧ 2 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ X : ℝ, 0 < X →
      L ^ A₀ ≤ Real.log X / 3 →
      ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
        ∀ gMinus gPlus : ℕ → ℂ,
          PositiveBoundedMultiplicative gMinus →
          PositiveBoundedMultiplicative gPlus →
          (DistanceLowerBound gMinus (X ^ (2 : ℕ))
              ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) ∨
           DistanceLowerBound gPlus (X ^ (2 : ℕ))
              ((2 * L) ^ (5 : ℕ)) (24 * Real.log L)) →
          ∀ (h ℓ : ℕ) (b : ℤ), 1 ≤ h →
            (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ ℓ →
            (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
              ‖progressionCorrelationSum gMinus gPlus 0 (h : ℤ) b ℓ 0 ⌊x⌋₊‖ / x ≤
                C * L ^ (-τ)

/-- Paper: as:twists, the conjugated twist sum on (U,V].
-/
def primeTwistBlockSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t U V : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range (⌊V⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ U < (p : ℝ)),
    (starRingEnd ℂ)
      (χ (p : ZMod q) *
        Complex.exp (((t * Real.log p : ℝ) : ℂ) * Complex.I)) / (p : ℂ)

/-- Paper: as:twists; a statement about primes alone.
-/
def PrimeBlockInput : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ (2 : ℕ) →
        ((χ ≠ 1 ∨ 10 * lam X ≤ |t|) →
          ‖primeTwistBlockSum χ t
              (Real.exp (Real.log X ^ (3 / 4 : ℝ))) X‖ ≤ C) ∧
        (χ = 1 → Real.log X ^ (-1 / 2 : ℝ) ≤ |t| → |t| < 10 * lam X →
          ‖primeTwistBlockSum χ t
              (Real.exp (Real.log X ^ (1 / 2 : ℝ))) (X ^ (2 : ℕ))‖ ≤ C)

/-- Paper: as:half-cutoff, with dκ = κ/8.
-/
def PartialPrimeDistance (κ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
        MertensDensity P₀ κ B → ∀ (g : ℕ → ℂ) (ϑ : ℝ),
          PositiveBoundedMultiplicative g → PartialPrimeValues P₀ A X g ϑ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) ϑ →
          DistanceLowerBound g (X ^ (2 : ℕ))
            (Real.log X ^ (1 / 125 : ℝ)) ((κ / 8) * Real.sqrt (lam X))

end LambertDigits.Correlation.Interface

end
