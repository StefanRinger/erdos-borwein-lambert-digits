import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PermutationEventStep
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.TriangularAtoms

/-!
# Several swap pivots: the causal permutation chain rule

Each row uses a genuine permutation factor of the finite sample space.
The concrete label-swap comparison is summed over actual prefix classes,
then over the other factors, and finally iterated over the causal rows.
Different rows may use the same cell. Their events need not be independent.
No one-row or joint atom estimate is postulated.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Pivot
open scoped Classical
noncomputable section

/-- One row with a literal permutation factor; every other factor is frozen
before applying the proved prefix-class swap theorem. -/
theorem permutation_fibre_event_mass_le {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
    (E : Ω ≃ β × Equiv.Perm α)
    (s : Finset α) (r : α) (hr : r ∉ s)
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (C : ℝ) (hC : 0 ≤ C)
    (hswap : ∀ z u v σ,
      w (E.symm (z, σ)) ≤ C * w (E.symm (z, swapLabels u v σ)))
    (P Q : Ω → Prop)
    (hP : ∀ z τ σ, σ ∈ prefixPerms s τ →
      (P (E.symm (z, σ)) ↔ P (E.symm (z, τ))))
    (hQ : ∀ z τ σ, σ ∈ prefixPerms s τ → ∀ ρ, ρ ∈ prefixPerms s τ →
      Q (E.symm (z, σ)) → Q (E.symm (z, ρ)) → σ r = ρ r) :
    (∑ x ∈ univ.filter (fun x => P x ∧ Q x), w x) ≤
      C / ((Fintype.card α - s.card : ℕ) : ℝ) * ∑ x ∈ univ.filter P, w x := by
  simp only [sum_filter]
  rw [← E.symm.sum_comp (fun x => if P x ∧ Q x then w x else 0),
    ← E.symm.sum_comp (fun x => if P x then w x else 0),
    Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro z hz
  simpa only [sum_filter] using permutation_event_mass_le s r hr
    (fun σ => w (E.symm (z, σ))) (fun σ => hw _) C hC (hswap z)
    (fun σ => P (E.symm (z, σ))) (fun σ => Q (E.symm (z, σ))) (hP z) (hQ z)

/-- Full joint mass from actual swap comparisons. Earlier row events must be
constant when the already exposed rank assignments are fixed; the current
row admits at most one still-available label. These are deterministic causal
conditions, not probability or independence hypotheses. -/
theorem triangular_permutation_mass_le {Ω : Type*} [Fintype Ω] {R : ℕ}
    (α β : Fin R → Type*) [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    [∀ r, Fintype (β r)]
    (E : ∀ r, Ω ≃ β r × Equiv.Perm (α r))
    (s : ∀ r, Finset (α r)) (rank : ∀ r, α r) (hrank : ∀ r, rank r ∉ s r)
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 < B)
    (hsize : ∀ r, B ≤ ((Fintype.card (α r) - (s r).card : ℕ) : ℝ))
    (hswap : ∀ r z u v σ,
      w ((E r).symm (z, σ)) ≤ C * w ((E r).symm (z, swapLabels u v σ)))
    (row : Fin R → Ω → Prop)
    (hcausal : ∀ r j, j.val < r.val → ∀ z τ σ, σ ∈ prefixPerms (s r) τ →
      (row j ((E r).symm (z, σ)) ↔ row j ((E r).symm (z, τ))))
    (hunique : ∀ r z τ σ, σ ∈ prefixPerms (s r) τ →
      ∀ ρ, ρ ∈ prefixPerms (s r) τ →
        row r ((E r).symm (z, σ)) → row r ((E r).symm (z, ρ)) →
          σ (rank r) = ρ (rank r)) :
    (∑ x ∈ univ.filter (fun x => ∀ r, row r x), w x) ≤
      (C / B) ^ R * ∑ x, w x := by
  have hpref : ∀ n, n ≤ R →
      (∑ x ∈ univ.filter (rowPrefix row n), w x) ≤
        (C / B) ^ n * ∑ x, w x := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp only [rowPrefix_zero, filter_true, pow_zero, one_mul, le_rfl]
    | succ n ih =>
      intro hn
      have hnR : n < R := by omega
      let r : Fin R := ⟨n, hnR⟩
      have hstep0 := permutation_fibre_event_mass_le (E r) (s r) (rank r) (hrank r)
        w hw C hC (hswap r) (rowPrefix row n) (row r)
        (by
          intro z τ σ hσ
          constructor <;> intro hp j hj
          · exact (hcausal r j hj z τ σ hσ).1 (hp j hj)
          · exact (hcausal r j hj z τ σ hσ).2 (hp j hj))
        (hunique r)
      have hfactor := div_le_div_of_nonneg_left hC hB (hsize r)
      have hstep : (∑ x ∈ univ.filter (rowPrefix row (n + 1)), w x) ≤
          C / B * ∑ x ∈ univ.filter (rowPrefix row n), w x := by
        have hstep1 := hstep0.trans (mul_le_mul_of_nonneg_right hfactor
          (sum_nonneg fun x hx => (hw x).le))
        simpa only [rowPrefix_succ hnR row] using hstep1
      calc
        _ ≤ C / B * ∑ x ∈ univ.filter (rowPrefix row n), w x := hstep
        _ ≤ C / B * ((C / B) ^ n * ∑ x, w x) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg hC hB.le)
        _ = (C / B) ^ (n + 1) * ∑ x, w x := by rw [pow_succ]; ring
  have hfinal : rowPrefix row R = fun x => ∀ r, row r x := by
    funext x
    apply propext
    exact ⟨fun h r => h r r.isLt, fun h r _ => h r⟩
  simpa only [hfinal] using hpref R le_rfl

end
end LambertDigits.Digits.Foundation.EntropyTransfer
