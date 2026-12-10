import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.SafeCell

/-!
# Actual Poisson product weights on safe cells

The Poisson exchange and geometry estimates connect to the product
weights. For a target code, the actual number of matching free positions
is retained; no injectivity assumption on the code is needed.

This does not establish the construction of the paper's arithmetic
cells or their connection to this finite distribution.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The actual conditional Poisson product law for an arbitrary set
of positions. The exchange ratios follow from the exponent matrix. -/
theorem poisson_set_probability_le {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (E : α → α → ℕ)
    (hbal : ∀ u v r t, E u r + E v t = E u t + E v r)
    (hlower : ∀ u r, m ≤ (E u r : ℝ) + 1)
    (hrow : ∀ u v r, |(E v r : ℝ) - E u r| ≤ D)
    (hcol : ∀ u r t, |(E u t : ℝ) - E u r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (S : Finset α) :
    (∑ σ ∈ placementEvent s τ c₀ S, poissonAssignmentWeight μ E σ) /
      (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ E σ) ≤
      Real.exp (R * D / m) * S.card / (availableLabels s τ).card := by
  have hΛ : 1 ≤ Real.exp (R * D / m) := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (div_nonneg (mul_nonneg hR hD) hm.le)
  have htotal := prefix_assignmentWeight_pos s τ
    (fun u c => poissonWeight μ (E u c)) (fun u c => poissonWeight_pos hμ _)
  have hpair : fixedCardComparison s τ c₀
      (fun u c => poissonWeight μ (E u c)) (Real.exp (R * D / m)) := by
    intro u hu v hv huv c hc hcc
    simpa [mul_comm] using
      poisson_matrix_pair_le hμ hm E hbal hlower hrow hcol u v c₀ c
  exact exchange_conditional s τ c₀ hc₀ S
    (fun u c => poissonWeight μ (E u c))
    (fun u c => (poissonWeight_pos hμ _).le)
    (Real.exp (R * D / m)) hΛ htotal hpair

/-- The safe integer cell generates the natural-number exponent matrix
itself. The atom estimate is not a hypothesis of this theorem. -/
theorem safe_cell_set_probability_le
    (A q : α → ℤ) {aLo aHi μ H R D : ℝ}
    (hμ : 0 < μ) (hH : H < μ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hq : safePositions q aLo aHi μ H)
    (hrow : ∀ u v, |(A v : ℝ) - A u| ≤ D)
    (hcol : ∀ r t, |(q t : ℝ) - q r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (S : Finset α) :
    (∑ σ ∈ placementEvent s τ c₀ S,
        poissonAssignmentWeight μ (safeExponents A q) σ) /
      (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ (safeExponents A q) σ) ≤
      Real.exp (R * D / (μ - H)) * S.card / (availableLabels s τ).card := by
  have hnonneg := safe_position_pair_nonneg A q hH hA hq
  apply poisson_set_probability_le hμ (sub_pos.mpr hH) hR hD (safeExponents A q)
    (safeExponents_rectangle A q hnonneg)
  · intro u c
    rw [safeExponents_cast A q hnonneg]
    have hbulk := (safe_position_pair_bulk A q hA hq u c).1
    linarith
  · exact safeExponents_row_bound A q hnonneg hrow
  · exact safeExponents_column_bound A q hnonneg hcol
  · exact hc₀

/-- For an arbitrary codeword, exactly the actual code fiber among the
free positions is counted. Collisions are neither excluded nor discarded. -/
theorem safe_cell_word_probability_le_multiplicity
    {β : Type*} [DecidableEq β]
    (A q : α → ℤ) {aLo aHi μ H R D : ℝ}
    (hμ : 0 < μ) (hH : H < μ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hA : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi)
    (hq : safePositions q aLo aHi μ H)
    (hrow : ∀ u v, |(A v : ℝ) - A u| ≤ D)
    (hcol : ∀ r t, |(q t : ℝ) - q r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (c₀ : α) (hc₀ : c₀ ∉ s)
    (code : α → β) (b : β) :
    (∑ σ ∈ wordFiber s τ c₀ code b,
        poissonAssignmentWeight μ (safeExponents A q) σ) /
      (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ (safeExponents A q) σ) ≤
      Real.exp (R * D / (μ - H)) *
        ((availableLabels s τ).filter fun u => code u = b).card /
          (availableLabels s τ).card := by
  have hevent : placementEvent s τ c₀
      ((availableLabels s τ).filter fun u => code u = b) =
        wordFiber s τ c₀ code b := by
    ext σ
    simp only [placementEvent, wordFiber, Finset.mem_filter]
    constructor
    · rintro ⟨hpre, hu, hcode⟩
      exact ⟨hpre, hcode⟩
    · rintro ⟨hpre, hcode⟩
      exact ⟨hpre, rank_mem_available hc₀ hpre, hcode⟩
  rw [← hevent]
  exact safe_cell_set_probability_le A q hμ hH hR hD hA hq hrow hcol
    s τ c₀ hc₀ ((availableLabels s τ).filter fun u => code u = b)

#print axioms poisson_set_probability_le
#print axioms safe_cell_set_probability_le
#print axioms safe_cell_word_probability_le_multiplicity

end

end LambertDigits.Resonance.Geometry.Converse
