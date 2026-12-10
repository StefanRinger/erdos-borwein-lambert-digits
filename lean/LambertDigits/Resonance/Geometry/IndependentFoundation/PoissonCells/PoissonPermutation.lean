import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.FinitePermutation
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonMatrix

/-!
# A concrete Poisson permutation law and its local word atom bound

The final hypotheses are the additive rectangle identity, bulk lower
bounds, and row/column diameters of a natural exponent matrix. The
Poisson swap comparison and the finite permutation atom estimate are
derived in the imported modules, then joined here. No final atom bound
is among the hypotheses.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def poissonAssignmentWeight (μ : ℝ) (E : α → α → ℕ) (σ : Equiv.Perm α) : ℝ :=
  assignmentWeight (fun u r => poissonWeight μ (E u r)) σ

theorem poissonAssignmentWeight_swap_le {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (hR : 0 ≤ R) (hD : 0 ≤ D) (E : α → α → ℕ)
    (hbal : ∀ u v r t, E u r + E v t = E u t + E v r)
    (hlower : ∀ u r, m ≤ (E u r : ℝ) + 1)
    (hrow : ∀ u v r, |(E v r : ℝ) - E u r| ≤ D)
    (hcol : ∀ u r t, |(E u t : ℝ) - E u r| ≤ R)
    (u v : α) (σ : Equiv.Perm α) :
    poissonAssignmentWeight μ E σ ≤
      Real.exp (R * D / m) * poissonAssignmentWeight μ E (swapLabels u v σ) := by
  apply assignmentWeight_swap_le
    (fun u r => poissonWeight μ (E u r)) (fun u r => (poissonWeight_pos hμ _).le)
  · simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (div_nonneg (mul_nonneg hR hD) hm.le)
  · exact poisson_matrix_pair_le hμ hm E hbal hlower hrow hcol

theorem poisson_rank_probability_le {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (hR : 0 ≤ R) (hD : 0 ≤ D) (E : α → α → ℕ)
    (hbal : ∀ u v r t, E u r + E v t = E u t + E v r)
    (hlower : ∀ u r, m ≤ (E u r : ℝ) + 1)
    (hrow : ∀ u v r, |(E v r : ℝ) - E u r| ≤ D)
    (hcol : ∀ u r t, |(E u t : ℝ) - E u r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (u : α) (hu : u ∈ availableLabels s τ) :
    (∑ σ ∈ rankFiber s τ r u, poissonAssignmentWeight μ E σ) /
        (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ E σ) ≤
      Real.exp (R * D / m) / (availableLabels s τ).card := by
  apply rankFiber_probability_le s τ r hr u hu
  · exact prefix_assignmentWeight_pos s τ
      (fun u r => poissonWeight μ (E u r)) (fun u r => poissonWeight_pos hμ _)
  · intro v hv σ hσ
    exact poissonAssignmentWeight_swap_le hμ hm hR hD E hbal hlower hrow hcol u v σ

/-- Actual word atom bound for an injective available-label code. -/
theorem poisson_word_probability_le {β : Type*} [DecidableEq β] {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (hR : 0 ≤ R) (hD : 0 ≤ D) (E : α → α → ℕ)
    (hbal : ∀ u v r t, E u r + E v t = E u t + E v r)
    (hlower : ∀ u r, m ≤ (E u r : ℝ) + 1)
    (hrow : ∀ u v r, |(E v r : ℝ) - E u r| ≤ D)
    (hcol : ∀ u r t, |(E u t : ℝ) - E u r| ≤ R)
    (s : Finset α) (τ : Equiv.Perm α) (r : α) (hr : r ∉ s)
    (code : α → β) (hcode : ∀ u ∈ availableLabels s τ,
      ∀ v ∈ availableLabels s τ, code u = code v → u = v) (b : β) :
    (∑ σ ∈ wordFiber s τ r code b, poissonAssignmentWeight μ E σ) /
        (∑ σ ∈ prefixPerms s τ, poissonAssignmentWeight μ E σ) ≤
      Real.exp (R * D / m) / (availableLabels s τ).card := by
  apply wordFiber_probability_le s τ r hr code hcode
    (poissonAssignmentWeight μ E) (Real.exp (R * D / m)) (Real.exp_pos _).le
  · exact prefix_assignmentWeight_pos s τ
      (fun u r => poissonWeight μ (E u r)) (fun u r => poissonWeight_pos hμ _)
  · intro u hu v hv σ hσ
    exact poissonAssignmentWeight_swap_le hμ hm hR hD E hbal hlower hrow hcol u v σ

end

end LambertDigits.Digits.Foundation.PoissonCells
