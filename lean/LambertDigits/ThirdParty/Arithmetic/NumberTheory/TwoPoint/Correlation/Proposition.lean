/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIBasic



namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface
noncomputable section

/-- The local hypothesis used here: prime values of modulus one and
the power rule at every prime in the supply interval. -/
def PowerOnReserveInterval (L : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → L < (p : ℝ) → (p : ℝ) ≤ Real.exp L →
    ‖f p‖ = 1 ∧ ∀ v : ℕ, f (p ^ v) = f p ^ v

/-- The unnormalized positive progression prefix with positive distance. -/
def pPrefix (fMinus fPlus : ℕ → ℂ) (h ℓ : ℕ) (b : ℤ) (x : ℝ) : ℂ :=
  progressionCorrelationSum fMinus fPlus 0 (h : ℤ) b ℓ 0 ⌊x⌋₊

/-- Proposition P at a free auxiliary scale. All constants and the threshold
for large L precede h, ℓ, b, and the factors. The condition τ≤1/100 is a
harmless reduction of the positive graph exponent. -/
def PropP : Prop :=
  ∃ (A₀ : ℕ) (τ C L₀ : ℝ), 1000 ≤ A₀ ∧ 0 < τ ∧ τ ≤ 1 / 100 ∧
    0 < C ∧ 1 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L →
    ∀ x : ℝ, Real.exp (L ^ A₀) ≤ x →
    ∀ (h ℓ : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      1 ≤ ℓ → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
    ∀ (fMinus fPlus : ℕ → ℂ),
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      PowerOnReserveInterval L fMinus → PowerOnReserveInterval L fPlus →
    ∀ B₀ : ℝ, 1 ≤ B₀ →
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        ShortIntervalCondition B₀ L x η fMinus ∨ ShortIntervalCondition B₀ L x η fPlus) →
      ‖pPrefix fMinus fPlus h ℓ b x‖ ≤ C * (1 + B₀) * x * L ^ (-τ)

/-- The prefix estimate used by the correlation argument after local
completion. Unlike Theorem AS, it treats only unshifted prefixes and
a positive distance; it is an intermediate input statement. -/
def ActivePrefixBound : Prop :=
  ∃ b τ C : ℝ, 0 < b ∧ 0 < τ ∧ τ ≤ 1 / 100 ∧ 0 < C ∧
    ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (fMinus fPlus : ℕ → ℂ) (ϑ : ℝ),
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      (FullyActive A X fMinus ϑ ∨ FullyActive A X fPlus ϑ) →
      DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) ϑ →
    ∀ (h ℓ : ℕ) (r : ℤ), 1 ≤ h →
      (h : ℝ) ≤ Real.exp (b * Real.sqrt (lam X)) ^ (1 / 100 : ℝ) →
      1 ≤ ℓ →
      (ℓ : ℝ) ≤ Real.exp (b * Real.sqrt (lam X)) ^ (1 / 100 : ℝ) →
    ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
      ‖pPrefix fMinus fPlus h ℓ r x‖ ≤
        C * x * Real.exp (-(b * τ * Real.sqrt (lam X)))

end
end LambertDigits.Correlation.Construction
