import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonCellProduct
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PermutationChainEntropy

/-!
# Actual several-cell Poisson word atoms and entropy

The sample law is the normalized product of the genuine safe exponent
matrices. The one-cell factor equivalence and all swap comparisons are
constructed in PoissonCellProduct. Rows may select the same cell repeatedly.
Only the deterministic triangular/code-injectivity interface remains for a
particular digit word; no joint atom, conditional atom or entropy bound is
an input.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical
noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

def poissonCellSample (F : ∀ c, SafePoissonCell (α c)) : Sample (∀ c, Equiv.Perm (α c)) :=
  positiveFiniteSample (poissonCellProduct α F) (poissonCellProduct_pos α F)

lemma remaining_labels_ge_half {δ : Type*} [Fintype δ]
    (s : Finset δ) (M : ℕ) (hcell : 7 * M ≤ 8 * Fintype.card δ)
    (hprefix : 4 * s.card ≤ M) :
    (M : ℝ) / 2 ≤ ((Fintype.card δ - s.card : ℕ) : ℝ) := by
  have hh : M ≤ 2 * (Fintype.card δ - s.card) := by omega
  have hh' : (M : ℝ) ≤ 2 * ((Fintype.card δ - s.card : ℕ) : ℝ) := by exact_mod_cast hh
  linarith

variable {γ : Type*} [DecidableEq γ] {R : ℕ}

theorem poisson_cells_code_law_le
    (F : ∀ c, SafePoissonCell (α c)) (M : ℕ) (hM : 0 < M) (ε : ℝ)
    (hcost : ∀ c, (F c).cost ≤ ε)
    (cell : Fin R → κ) (s : ∀ r, Finset (α (cell r))) (rank : ∀ r, α (cell r))
    (hrank : ∀ r, rank r ∉ s r)
    (hcell : ∀ r, 7 * M ≤ 8 * Fintype.card (α (cell r)))
    (hprefix : ∀ r, 4 * (s r).card ≤ M)
    (code : Fin R → (∀ c, Equiv.Perm (α c)) → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j ((cellFactorEquiv α (cell r)).symm (z, σ)) =
        code j ((cellFactorEquiv α (cell r)).symm (z, τ)))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r ((cellFactorEquiv α (cell r)).symm (z, σ)) =
          code r ((cellFactorEquiv α (cell r)).symm (z, ρ)) →
            σ (rank r) = ρ (rank r)) (b : Fin R → γ) :
    (poissonCellSample α F).law (fun x r => code r x) b ≤
      (2 * Real.exp ε / M) ^ R := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh := permutation_chain_code_law_le
    (fun r => α (cell r)) (fun r => OtherCellAssignments α (cell r))
    (fun r => cellFactorEquiv α (cell r)) s rank hrank
    (poissonCellProduct α F) (poissonCellProduct_pos α F)
    (Real.exp ε) ((M : ℝ) / 2) (Real.exp_pos _).le (by positivity)
    (fun r => remaining_labels_ge_half (s r) M (hcell r) (hprefix r))
    (fun r => poissonCellProduct_swap_le_uniform α F ε hcost (cell r))
    code hcausal hunique b
  have he : Real.exp ε / ((M : ℝ) / 2) = 2 * Real.exp ε / M := by ring
  simpa only [poissonCellSample, he] using hh

/-- The true multi-pivot entropy lower bound of the finite safe-cell model. -/
theorem poisson_cells_code_entropy_ge
    (F : ∀ c, SafePoissonCell (α c)) (M : ℕ) (hM : 0 < M) (ε : ℝ)
    (hcost : ∀ c, (F c).cost ≤ ε)
    (cell : Fin R → κ) (s : ∀ r, Finset (α (cell r))) (rank : ∀ r, α (cell r))
    (hrank : ∀ r, rank r ∉ s r)
    (hcell : ∀ r, 7 * M ≤ 8 * Fintype.card (α (cell r)))
    (hprefix : ∀ r, 4 * (s r).card ≤ M)
    (code : Fin R → (∀ c, Equiv.Perm (α c)) → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j ((cellFactorEquiv α (cell r)).symm (z, σ)) =
        code j ((cellFactorEquiv α (cell r)).symm (z, τ)))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r ((cellFactorEquiv α (cell r)).symm (z, σ)) =
          code r ((cellFactorEquiv α (cell r)).symm (z, ρ)) →
            σ (rank r) = ρ (rank r)) :
    (R : ℝ) * (Real.log (M : ℝ) - Real.log 2 - ε) ≤
      (poissonCellSample α F).H (fun x r => code r x) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh := permutation_chain_code_entropy_ge
    (fun r => α (cell r)) (fun r => OtherCellAssignments α (cell r))
    (fun r => cellFactorEquiv α (cell r)) s rank hrank
    (poissonCellProduct α F) (poissonCellProduct_pos α F)
    (Real.exp ε) ((M : ℝ) / 2) (Real.exp_pos _) (by positivity)
    (fun r => remaining_labels_ge_half (s r) M (hcell r) (hprefix r))
    (fun r => poissonCellProduct_swap_le_uniform α F ε hcost (cell r))
    code hcausal hunique
  rw [Real.log_div hM'.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hh
  exact hh

end
end LambertDigits.Digits.Foundation.EntropyTransfer
