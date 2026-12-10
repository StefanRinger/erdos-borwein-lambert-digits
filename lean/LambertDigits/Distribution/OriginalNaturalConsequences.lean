import LambertDigits.Partial.OriginalNaturalLaws
import LambertDigits.Distribution.PartialCorrelations

/-! # Natural laws of the partially active series

Both the partially active and half-active additive-shift inputs
are discharged without an additional analytic parameter.
-/
noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: thm:res-partial (Theorem 3.19(ii)), complete original
natural laws, positive word frequencies and nonnormality for kappa != 1/2.
-/
theorem partialOriginalNaturalLaws {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 0 < r) :
    LambertDigits.Partial.OriginalNaturalLaws d r :=
  LambertDigits.Partial.partialOriginalNaturalLaws d theoremASPartialUniform hhalf r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and prop:half-import
(Proposition E.16(i)), complete original natural laws in the half case.
-/
theorem halfOriginalNaturalLaws :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
      (∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
      ∀ r : ℕ, 0 < r → LambertDigits.Partial.OriginalNaturalLaws d r :=
  LambertDigits.Partial.halfOriginalNaturalLaws halfPolynomialCorrelationSource

/-- Paper: thm:res-partial (Theorem 3.19(ii)), both alternatives in
one common original natural-law head with one absolute half-case constant.
-/
theorem originalNaturalAlternatives :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      (d.factors.κ₀ ≠ (1 / 2 : ℝ) ∨
        (d.factors.κ₀ = (1 / 2 : ℝ) ∧ ∃ A' : ℝ, 1 ≤ A' ∧
          ∀ᶠ X : ℝ in atTop,
            C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X)) →
      ∀ r : ℕ, 0 < r → LambertDigits.Partial.OriginalNaturalLaws d r :=
  LambertDigits.Partial.originalNaturalAlternatives theoremASPartialUniform
    halfPolynomialCorrelationSource

end LambertDigits.Distribution
