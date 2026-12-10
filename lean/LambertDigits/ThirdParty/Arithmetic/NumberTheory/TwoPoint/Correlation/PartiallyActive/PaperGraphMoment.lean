/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphInteger
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperDeletion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Circuits.BravermanDepth22Theorem

/-! # The complete graph moment of the final paper,  Lemma E.9
-/
noncomputable section
set_option maxHeartbeats 1000000
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction
open ComplexGraph

/-- Paper: as:graph (Lemma E.9). The absolute constant and sampling exponent precede
`W`; the scale threshold precedes every shift, modulus, bin, phase table and origin.
The two expectations are the independent product law and every consecutive integer-origin interval. -/
theorem paperGraphMoment :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ A₀ : ℕ, 1000 ≤ A₀ ∧
      ∀ (W : ℝ) (hW : 1 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hL : 1 ≤ L)
        (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      let bound := (Real.exp (4 * primeSupplyCount W L) *
        (C₂ * Real.sqrt W) ^ primeSupplyCount W L) ^ (2 * ⌊L⌋₊)
      graphProductMoment h l b W L η j hh hL hW hshift ξ ≤ bound ∧
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A₀ / 2) ≤ (N : ℝ) →
        graphIntegerMoment h l b W L η j hh hL hW hshift ξ a N ≤ bound := by
  obtain ⟨A, hA, ht⟩ := eventually_graphIntegerMoment bravermanDepth22Input
  refine ⟨absoluteGraphConstant, absoluteGraphConstant_pos, A, hA, ?_⟩
  intro W hW
  filter_upwards [eventually_graphProductMoment W hW, ht W hW] with L hp hi
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ
  exact ⟨hp h l b hh hl hshift hL η hη hηone j ξ hξ,
    hi h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ⟩

#check @paperGraphMoment
#print axioms paperGraphMoment
end LambertDigits.Correlation.Construction
