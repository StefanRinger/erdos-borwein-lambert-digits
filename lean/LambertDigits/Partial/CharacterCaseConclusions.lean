import LambertDigits.Partial.CharacterCasePrimeInput
import LambertDigits.Partial.CharacterCaseMismatch

/-! # All four character-case consequences for the actual partially active data -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), the actual
partially active pure data have one nonprincipal primitive real witness,
their true active Mertens density is one half, and every literal allowed
half-mismatch tends to zero. The only analytic argument is the existing
prime-only input, which the assembly discharges. -/
theorem characterCaseConclusions (hblocks : PrimeBlockInput)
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
      (∀ A : ℝ, 1 ≤ A → Tendsto (halfMismatch d.factors.P₀ A) atTop (𝓝 0)) := by
  obtain ⟨q, hq, χ, hprimitive, hreal, hsum⟩ := hcase
  refine ⟨q, hq, χ, hprimitive, hreal, hsum,
    characterMismatchNonprincipal d.factors.κ₀_pos d.factors.active_mertens χ hsum,
    ?_, ?_, ?_⟩
  · intro n hn ψ hψprimitive hψreal hψsum
    exact characterCaseWitnessUnique hblocks d.factors.P₀ hq hn χ ψ
      hprimitive hψprimitive hreal hψreal hsum hψsum
  · exact characterCaseDensityHalf hblocks d.factors.κ₀_pos d.factors.active_mertens
      hq χ hreal hsum
  · intro A hA
    exact characterCaseMismatchTendsto d.factors.P₀ hq χ hreal hsum A hA

end LambertDigits.Partial
