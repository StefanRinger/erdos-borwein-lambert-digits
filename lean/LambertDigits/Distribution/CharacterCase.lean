import LambertDigits.Partial.CharacterCaseConclusions
import LambertDigits.Distribution.PartiallyActive

/-! # All four character-case consequences for the actual partially active data -/

noncomputable section
open Filter LambertDigits.Correlation.Interface LambertDigits.Partial
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: def:half-character-case (Definition E.17), all four
literal conclusions for the actual partially active pure data.
-/
theorem characterCaseConclusions
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hcase : CharacterCase d.factors.P₀) :
    ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive ∧ χ.IsQuadratic ∧
      Summable (characterMismatchTerm d.factors.P₀ χ) ∧ χ ≠ 1 ∧
      (∀ n : ℕ, 0 < n → ∀ ψ : DirichletCharacter ℂ n,
        ψ.IsPrimitive → ψ.IsQuadratic →
        Summable (characterMismatchTerm d.factors.P₀ ψ) →
          (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = ⟨n, ψ⟩) ∧
      d.factors.κ₀ = 1 / 2 ∧
      (∀ A : ℝ, 1 ≤ A → Tendsto (halfMismatch d.factors.P₀ A) atTop (𝓝 0)) :=
  LambertDigits.Partial.characterCaseConclusions primeBlockInput d hcase

end LambertDigits.Distribution
