import LambertDigits.Partial.OriginalPairConditions
import LambertDigits.Partial.OriginalPairLimits
import LambertDigits.Distribution.PartialCorrelations

/-! # Closed original pair bounds for partially active data -/
noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original U-class
pair excess when kappa differs from one half, on the full real scale.
-/
theorem partialOriginalPaperExcess {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 0 < r) :
    ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0) :=
  LambertDigits.Partial.partialOriginalPaperExcess d theoremASPartialUniform hhalf r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original classwise
real dyadic pair limits follow from the exact original pair criterion.
-/
theorem partialOriginalClassDyadicLimits {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r R : ℕ) (hr : 0 < r) (hR : 0 < R) :
    d.ClassDyadicLimits r R :=
  LambertDigits.Partial.originalClassDyadicLimitsOfExcess d r R hr
    (partialOriginalPaperExcess d hhalf r hr R hR)

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and prop:half-import
(Proposition E.16(i)), the original U-class pair excess at half density. The absolute mismatch constant precedes all data and base powers.
-/
theorem halfOriginalPaperExcess :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
      (∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
      ∀ r : ℕ, 0 < r → ∀ R : ℕ, 0 < R →
        Tendsto (d.paperExcess r R) atTop (𝓝 0) :=
  LambertDigits.Partial.halfOriginalPaperExcess halfPolynomialCorrelationSource

end LambertDigits.Distribution
