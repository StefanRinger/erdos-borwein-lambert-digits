import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Mixture
import Mathlib.Data.Fintype.Sum

/-! # Entropy of selected coordinates

The entropy of omitted coordinates is at most their alphabet capacity.
Consequently a full-vector entropy bound with an additive loss transfers to
every subvector with exactly the same additive loss. This is the entropy form
of marginalizing the cell bound in the addendum's Proposition.
-/

open Finset Real

namespace LambertDigits.Averages.Sample

variable {ι α κ κ' : Type*} [DecidableEq α]
variable (S : LambertDigits.Averages.Sample ι)

/-- Reindexing finitely many coordinates does not change entropy. -/
theorem H_reindex_eq [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (X : ι → κ' → α) :
    S.H (fun i j => X i (e j)) = S.H X := by
  classical
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i _ j _ h
    funext k
    exact congrFun h (e k)
  · apply S.H_le_of_determined
    intro i _ j _ h
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    exact congrFun h k

/-- Subadditivity in bits for any finite coordinate type. -/
theorem H_pi_fintype_le_sum_bits [Fintype κ] (X : ι → κ → α) :
    S.H X ≤ ∑ j : κ, S.H (fun i => X i j) := by
  classical
  let e := (Fintype.equivFin κ).symm
  have h := S.H_pi_le_sum_bits (fun i j => X i (e j))
  rw [S.H_reindex_eq e X] at h
  exact h.trans_eq (Fintype.sum_equiv e _ _ (fun _ => rfl))

/-- A finite vector of alphabet size `K` has at most its full capacity. -/
theorem H_natVector_le_capacity [Fintype κ] (X : ι → κ → ℕ) (K : ℕ)
    (hX : ∀ i ∈ S.s, ∀ j, X i j < K) :
    S.H X ≤ Fintype.card κ * logb 2 K := by
  classical
  calc S.H X ≤ ∑ j : κ, S.H (fun i => X i j) := S.H_pi_fintype_le_sum_bits X
    _ ≤ ∑ _j : κ, logb 2 K := by
      apply sum_le_sum
      intro j _
      simpa only [card_range] using
        S.H_le_logb_card (fun i => X i j) (range K) (fun i hi => mem_range.mpr (hX i hi j))
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

/-- Restricting coordinates preserves the full-vector additive entropy loss. -/
theorem H_subtype_ge_of_full [Fintype κ] (P : κ → Prop) [DecidablePred P]
    (X : ι → κ → ℕ) (K : ℕ) (δ : ℝ)
    (hX : ∀ i ∈ S.s, ∀ j, X i j < K)
    (hfull : Fintype.card κ * logb 2 K - δ ≤ S.H X) :
    Fintype.card {j // P j} * logb 2 K - δ ≤
      S.H (fun i (j : {j // P j}) => X i j.val) := by
  classical
  let Y := fun i (j : {j // P j}) => X i j.val
  let Z := fun i (j : {j // ¬P j}) => X i j.val
  have hsplit : S.H X ≤ S.H Y + S.H Z := by
    apply S.H_le_add_of_determined
    intro i _ j _ hY hZ
    funext k
    by_cases hk : P k
    · exact congrFun hY ⟨k, hk⟩
    · exact congrFun hZ ⟨k, hk⟩
  have hZ : S.H Z ≤ Fintype.card {j // ¬P j} * logb 2 K :=
    S.H_natVector_le_capacity Z K (fun i hi j => hX i hi j.val)
  have hcardNat : Fintype.card {j // P j} + Fintype.card {j // ¬P j} =
      Fintype.card κ := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  have hcardReal : (Fintype.card {j // P j} : ℝ) + Fintype.card {j // ¬P j} =
      Fintype.card κ := by exact_mod_cast hcardNat
  have hcapacity := congrArg (fun x : ℝ => x * logb 2 K) hcardReal
  simp only [add_mul] at hcapacity
  change _ ≤ S.H Y
  linarith

end LambertDigits.Averages.Sample
