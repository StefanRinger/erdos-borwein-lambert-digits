import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.SafeCellFiber
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteCover
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonCellChain

/-!
# The actual safe exponent-fiber law, with no artificial token entropy

The state space contains every natural exponent array with the recorded
position multisets. We normalize its literal product-Poisson weights.
The token projection has a proved constant multiplicity, so both every
observable's law and its entropy agree exactly with the permutation model.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical
noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

def poissonExponentSample (F : ∀ c, SafePoissonCell (α c)) : Sample (CellExponentState α F) :=
  positiveFiniteSample (poissonExponentWeight α F) (poissonExponentWeight_pos α F)

variable {γ : Type*} [DecidableEq γ]

theorem poisson_fiber_law_eq (F : ∀ c, SafePoissonCell (α c))
    (X : CellExponentState α F → γ) (b : γ) :
    (poissonCellSample α F).law (fun σ => X (cellExponentProjection α F σ)) b =
      (poissonExponentSample α F).law X b := by
  have h := positiveFiniteSample_cover_law (cellExponentProjection α F)
    (∏ c, tokenMultiplicity (F c).q) (cellPositionMultiplicity_pos α _)
    (fun z => by
      refine Eq.trans ?_ (cellExponentProjection_fiber_card α F z)
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (poissonExponentWeight α F) (poissonExponentWeight_pos α F) X b
  simpa only [poissonExponentWeight_projection, poissonCellSample, poissonExponentSample] using h

theorem poisson_fiber_entropy_eq (F : ∀ c, SafePoissonCell (α c))
    (X : CellExponentState α F → γ) :
    (poissonCellSample α F).H (fun σ => X (cellExponentProjection α F σ)) =
      (poissonExponentSample α F).H X := by
  have h := positiveFiniteSample_cover_entropy (cellExponentProjection α F)
    (∏ c, tokenMultiplicity (F c).q) (cellPositionMultiplicity_pos α _)
    (fun z => by
      refine Eq.trans ?_ (cellExponentProjection_fiber_card α F z)
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (poissonExponentWeight α F) (poissonExponentWeight_pos α F) X
  simpa only [poissonExponentWeight_projection, poissonCellSample, poissonExponentSample] using h

variable {R : ℕ}

/-- Joint atoms of the actual exponent fiber, derived from literal two-swaps. -/
theorem poisson_exponent_fiber_code_law_le
    (F : ∀ c, SafePoissonCell (α c)) (M : ℕ) (hM : 0 < M) (ε : ℝ)
    (hcost : ∀ c, (F c).cost ≤ ε)
    (cell : Fin R → κ) (s : ∀ r, Finset (α (cell r))) (rank : ∀ r, α (cell r))
    (hrank : ∀ r, rank r ∉ s r)
    (hcell : ∀ r, 7 * M ≤ 8 * Fintype.card (α (cell r)))
    (hprefix : ∀ r, 4 * (s r).card ≤ M)
    (code : Fin R → CellExponentState α F → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, σ))) =
        code j (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, τ))))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, σ))) =
          code r (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, ρ))) →
            σ (rank r) = ρ (rank r)) (b : Fin R → γ) :
    (poissonExponentSample α F).law (fun x r => code r x) b ≤ (2 * Real.exp ε / M) ^ R := by
  rw [← poisson_fiber_law_eq α F (fun x r => code r x) b]
  exact poisson_cells_code_law_le α F M hM ε hcost cell s rank hrank hcell hprefix
    (fun r σ => code r (cellExponentProjection α F σ)) hcausal hunique b

/-- The same joint entropy lower bound holds on the true natural exponent arrays. -/
theorem poisson_exponent_fiber_code_entropy_ge
    (F : ∀ c, SafePoissonCell (α c)) (M : ℕ) (hM : 0 < M) (ε : ℝ)
    (hcost : ∀ c, (F c).cost ≤ ε)
    (cell : Fin R → κ) (s : ∀ r, Finset (α (cell r))) (rank : ∀ r, α (cell r))
    (hrank : ∀ r, rank r ∉ s r)
    (hcell : ∀ r, 7 * M ≤ 8 * Fintype.card (α (cell r)))
    (hprefix : ∀ r, 4 * (s r).card ≤ M)
    (code : Fin R → CellExponentState α F → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, σ))) =
        code j (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, τ))))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, σ))) =
          code r (cellExponentProjection α F ((cellFactorEquiv α (cell r)).symm (z, ρ))) →
            σ (rank r) = ρ (rank r)) :
    (R : ℝ) * (Real.log (M : ℝ) - Real.log 2 - ε) ≤
      (poissonExponentSample α F).H (fun x r => code r x) := by
  rw [← poisson_fiber_entropy_eq α F (fun x r => code r x)]
  exact poisson_cells_code_entropy_ge α F M hM ε hcost cell s rank hrank hcell hprefix
    (fun r σ => code r (cellExponentProjection α F σ)) hcausal hunique

end
end LambertDigits.Digits.Foundation.EntropyTransfer
