/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.PartiallyActive
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # The literal half-density mismatch and distance statements

Paper: Equation E.8 and Lemma E.15.  Real Dirichlet characters are represented
by `MulChar.IsQuadratic`, which means that every value is zero, one or minus
one and includes the principal character.  The mismatch is an infimum of a
finite nonempty family whenever the displayed modulus cutoff is at least one;
this is proved in the accompanying mismatch module.
-/

noncomputable section
open scoped Classical BigOperators
namespace LambertDigits.Correlation.Interface

/-- Paper: lem:half-distance (Lemma E.15), the upper distance from an integer. -/
def PhaseDistanceAtMost (δ θ : ℝ) : Prop :=
  ∃ k : ℤ, |θ - (k : ℝ)| ≤ δ

/-- Paper: eq:half-mismatch (Equation E.8), the upper endpoint of the mismatch block. -/
def halfMismatchUpper (X : ℝ) : ℝ :=
  Real.exp (Real.log X ^ (2 / 5 : ℝ))

/-- Paper: eq:half-mismatch (Equation E.8), the exact active/real-minus-set mismatch. -/
def halfMismatchSum (P₀ : Set ℕ) (A X : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℝ :=
  ∑ p ∈ (Finset.range (⌊halfMismatchUpper X⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ lam X ^ A < (p : ℝ) ∧
      ((p ∈ P₀ ∧ χ (p : ZMod q) ≠ -1) ∨
       (p ∉ P₀ ∧ χ (p : ZMod q) = -1))), (1 : ℝ) / (p : ℝ)

/-- Paper: eq:half-mismatch (Equation E.8), all real characters including the principal ones. -/
def halfMismatchCandidates (P₀ : Set ℕ) (A X : ℝ) : Set ℝ :=
  {r | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsQuadratic ∧ halfMismatchSum P₀ A X χ = r}

/-- Paper: eq:half-mismatch (Equation E.8), the minimum over the finite real-character family. -/
def halfMismatch (P₀ : Set ℕ) (A X : ℝ) : ℝ :=
  sInf (halfMismatchCandidates P₀ A X)

/-- Paper: lem:half-distance (Lemma E.15), the near-half bound needs only the prime prescription. -/
def HalfNearDistance : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ,
      ∀ (g : ℕ → ℂ) (θ : ℝ), PositiveBoundedMultiplicative g →
        PartialPrimeValues P₀ A X g θ →
        PhaseDistanceAtMost (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2) →
        DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
          (min (lam X / 40) (halfMismatch P₀ A X) - 1)

/-- Paper: lem:half-distance (Lemma E.15), away from zero and one half. -/
def HalfAwayDistance (κ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g : ℕ → ℂ) (θ : ℝ), PositiveBoundedMultiplicative g →
          PartialPrimeValues P₀ A X g θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          DistanceAtLeast (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2) →
          DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
            ((κ / 8) * Real.sqrt (lam X))

/-- Paper: lem:half-distance (Lemma E.15), both displayed cases with one uniform threshold. -/
def HalfPrimeDistance (κ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
    ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g : ℕ → ℂ) (θ : ℝ), PositiveBoundedMultiplicative g →
          PartialPrimeValues P₀ A X g θ →
          (PhaseDistanceAtMost (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2) →
            DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
              (min (lam X / 40) (halfMismatch P₀ A X) - 1)) ∧
          (DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
            DistanceAtLeast (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2) →
            DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
              ((κ / 8) * Real.sqrt (lam X)))

end LambertDigits.Correlation.Interface
