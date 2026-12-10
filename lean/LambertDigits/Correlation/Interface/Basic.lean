import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Two-point correlation interface

The fully active case has `𝒫₀` equal to the set of all primes,
`κ = 1`, and absolute constants.
-/

namespace LambertDigits.Correlation.Interface

noncomputable section

/-- `e(t) = exp(2πit)`. -/
def ePhase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- `λ(X) = log log X`. -/
def lam (X : ℝ) : ℝ := Real.log (Real.log X)

/-- `δ ≤ ‖ϑ‖_{ℝ/ℤ}`, written without choosing a nearest integer. -/
def DistanceAtLeast (δ ϑ : ℝ) : Prop := ∀ k : ℤ, δ ≤ |ϑ - (k : ℝ)|

/-- Multiplicative, bounded in absolute value by one, and `g 1 = 1`; values at prime powers are unrestricted. -/
def UnitBoundedMultiplicative (g : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ‖g n‖ ≤ 1) ∧ g 1 = 1 ∧
    ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n

/-- Extension by zero to nonpositive integer arguments. -/
def extendByZero (g : ℕ → ℂ) (m : ℤ) : ℂ := if 0 < m then g m.toNat else 0

/-- Fully active prime values: `g(p) = e(ϑ)` for every prime `λ(X)^A < p ≤ X²`.
Smaller primes and higher prime powers are unrestricted. -/
def FullyActive (A X : ℝ) (g : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → lam X ^ A < (p : ℝ) → (p : ℝ) ≤ X ^ (2 : ℕ) → g p = ePhase ϑ

/-- `∑_{U < n ≤ V, n ≡ b mod ℓ} g₁(n + h₁) g₂(n + h₂)` over integers `n`.
For `I = (0, u]`, take `U = 0`, `V = ⌊u⌋₊`; for `I = (u, 2u]`, take `U = ⌊u⌋₊`, `V = ⌊2u⌋₊`. -/
def progressionCorrelationSum (g₁ g₂ : ℕ → ℂ) (h₁ h₂ b : ℤ) (ℓ U V : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Ioc U V).filter (fun n : ℕ => (n : ℤ) % (ℓ : ℤ) = b % (ℓ : ℤ)),
    extendByZero g₁ ((n : ℤ) + h₁) * extendByZero g₂ ((n : ℤ) + h₂)

/-- **Fully active two-point correlation bound**.
There are absolute constants `a, C > 0` such that, for every `A ≥ 1` and
all sufficiently large `X`, the following holds: if `g₁` is fully active
with `‖ϑ‖ ≥ λ^{-1/4}/2` and `g₂` is arbitrary, then for every residue `b`,
every modulus `1 ≤ ℓ ≤ exp(a√λ)`, distinct shifts `|hᵢ| ≤ exp(a√λ)` and
all `√X ≤ u ≤ X`, the normalized absolute progression sum over `(0, u]`
and over `(u, 2u]` is at most `C · exp(-a√λ)`, where `λ = log log X`.
-/
def FullyActiveCorrelationBound : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
        UnitBoundedMultiplicative g₁ → UnitBoundedMultiplicative g₂ →
        FullyActive A X g₁ ϑ →
        DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) ϑ →
        ∀ (b h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
          (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) →
          h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ 0 ⌊u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) ∧
            (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X)))

/-- Squared pretentious distance from `g` to `χ(n) n^{it}`, summed over primes
`p ≤ Z`, as in `squaredDistance … (characterTwist χ t)`. -/
def distQ (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t Z : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊Z⌋₊ + 1)).filter Nat.Prime,
    (1 - (g p * (starRingEnd ℂ)
        (χ (p : ZMod q) * Complex.exp (((t * Real.log p : ℝ) : ℂ) * Complex.I))).re) /
      (p : ℝ)

def PrimeDistanceInput : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (g : ℕ → ℂ) (ϑ : ℝ),
        UnitBoundedMultiplicative g → FullyActive A X g ϑ →
        DistanceAtLeast (ρ * lam X ^ (-(1 / 4 : ℝ))) ϑ →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ (2 : ℕ) →
            c₁ * Real.sqrt (lam X) ≤ distQ g χ t (X ^ (2 : ℕ))

end

end LambertDigits.Correlation.Interface
