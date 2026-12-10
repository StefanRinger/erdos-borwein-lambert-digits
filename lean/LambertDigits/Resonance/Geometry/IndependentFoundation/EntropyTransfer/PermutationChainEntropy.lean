import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PermutationChain

/-!
# Normalized joint atoms and entropy for the permutation chain

The sample is normalized from its actual positive finite weights. The joint
code bound follows from the proved permutation chain rule, and Shannon
entropy follows from that atom bound. No joint mass hypothesis is introduced.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

lemma positive_total_weight (w : Ω → ℝ) (hw : ∀ x, 0 < w x) : 0 < ∑ x, w x := by
  let x : Ω := Classical.choice (inferInstance : Nonempty Ω)
  exact (hw x).trans_le (single_le_sum (fun y hy => (hw y).le) (mem_univ x))

def positiveFiniteSample (w : Ω → ℝ) (hw : ∀ x, 0 < w x) : Sample Ω :=
  Sample.ofWeights univ w (fun x _ => (hw x).le) (positive_total_weight w hw)

variable {γ : Type*} [DecidableEq γ] {R : ℕ}

/-- A literal vector of row codes has the derived joint atom bound. -/
theorem permutation_chain_code_law_le
    (α β : Fin R → Type*) [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    [∀ r, Fintype (β r)]
    (E : ∀ r, Ω ≃ β r × Equiv.Perm (α r))
    (s : ∀ r, Finset (α r)) (rank : ∀ r, α r) (hrank : ∀ r, rank r ∉ s r)
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 < B)
    (hsize : ∀ r, B ≤ ((Fintype.card (α r) - (s r).card : ℕ) : ℝ))
    (hswap : ∀ r z u v σ,
      w ((E r).symm (z, σ)) ≤ C * w ((E r).symm (z, swapLabels u v σ)))
    (code : Fin R → Ω → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j ((E r).symm (z, σ)) = code j ((E r).symm (z, τ)))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r ((E r).symm (z, σ)) = code r ((E r).symm (z, ρ)) →
          σ (rank r) = ρ (rank r)) (b : Fin R → γ) :
    (positiveFiniteSample w hw).law (fun x r => code r x) b ≤ (C / B) ^ R := by
  have hmass := triangular_permutation_mass_le α β E s rank hrank w hw C B hC hB hsize hswap
    (fun r x => code r x = b r)
    (by
      intro r j hj z τ σ hσ
      rw [hcausal r j hj z τ σ hσ])
    (by
      intro r z τ σ hσ ρ hρ hbσ hbρ
      exact hunique r z τ σ hσ ρ hρ (hbσ.trans hbρ.symm))
  unfold positiveFiniteSample
  rw [Sample.law_ofWeights]
  apply (div_le_iff₀ (positive_total_weight w hw)).mpr
  apply le_of_eq_of_le ?_ hmass
  apply Finset.sum_congr
  · ext x
    simp only [mem_filter, mem_univ, true_and]
    exact funext_iff
  · intro x hx
    rfl

/-- Shannon entropy of the actual vector of causal codes. -/
theorem permutation_chain_code_entropy_ge
    (α β : Fin R → Type*) [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    [∀ r, Fintype (β r)]
    (E : ∀ r, Ω ≃ β r × Equiv.Perm (α r))
    (s : ∀ r, Finset (α r)) (rank : ∀ r, α r) (hrank : ∀ r, rank r ∉ s r)
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (C B : ℝ) (hC : 0 < C) (hB : 0 < B)
    (hsize : ∀ r, B ≤ ((Fintype.card (α r) - (s r).card : ℕ) : ℝ))
    (hswap : ∀ r z u v σ,
      w ((E r).symm (z, σ)) ≤ C * w ((E r).symm (z, swapLabels u v σ)))
    (code : Fin R → Ω → γ)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      code j ((E r).symm (z, σ)) = code j ((E r).symm (z, τ)))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        code r ((E r).symm (z, σ)) = code r ((E r).symm (z, ρ)) →
          σ (rank r) = ρ (rank r)) :
    (R : ℝ) * (Real.log B - Real.log C) ≤
      (positiveFiniteSample w hw).H (fun x r => code r x) := by
  have hH := (positiveFiniteSample w hw).H_ge_neg_log_of_law_le (fun x r => code r x)
    (pow_pos (div_pos hC hB) R)
    (permutation_chain_code_law_le α β E s rank hrank w hw C B hC.le hB hsize hswap
      code hcausal hunique)
  rw [Real.log_pow, Real.log_div hC.ne' hB.ne'] at hH
  linarith

end
end LambertDigits.Digits.Foundation.EntropyTransfer
