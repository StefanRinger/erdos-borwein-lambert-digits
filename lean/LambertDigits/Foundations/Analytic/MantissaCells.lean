import LambertDigits.Resonance.Geometry.Converse.Mantissas

/-! literal mantissa-cell adapter. The actual arbitrary integer start,
literal ceiling mantissas and factor 2 are preserved.
-/
noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:cells (Lemma F.16), literal mantissas at arbitrary
integer starting indices, with the exact factor 2 from the final text. -/
theorem literalMantissaCells {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ j₀ : ℤ, ∀ x η : ℝ,
      0 ≤ η → η ≤ (Δ : ℝ) ^ (-1 / (2 * κ)) →
      (((range Δ).filter (fun h : ℕ => x ≤ (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ∧
        (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ≤ x + η)).card : ℝ) ≤
        2 * (Δ : ℝ) * (Δ : ℝ) ^ (-1 / (2 * κ)) :=
  LambertDigits.Resonance.Geometry.Converse.cells_literal hκ hc₀ htype

end LambertDigits.Foundations.Analytic
