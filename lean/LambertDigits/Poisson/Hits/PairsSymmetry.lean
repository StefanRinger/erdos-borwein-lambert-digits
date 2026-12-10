import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

/-! # The exact factor two for symmetric source relations -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Poisson.Hits

/-- Every symmetric relation gives twice as many ordered distinct pairs
as pairs in strict source order. -/
theorem symmetric_source_pairs_factor_two (S : Finset ℕ)
    (rel : ℕ → ℕ → Prop) (hsym : ∀ p q, rel p q → rel q p) :
    (S.offDiag.filter fun p => rel p.1 p.2).card =
      2 * ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ rel p.1 p.2).card := by
  let T := S.offDiag.filter fun p => rel p.1 p.2
  have hlo : T.filter (fun p => p.1 < p.2) =
      (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ rel p.1 p.2) := by
    ext p
    simp only [T, mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq, _⟩, hr⟩, hlt⟩
      exact ⟨⟨hp, hq⟩, hlt, hr⟩
    · rintro ⟨⟨hp, hq⟩, hlt, hr⟩
      exact ⟨⟨⟨hp, hq, ne_of_lt hlt⟩, hr⟩, hlt⟩
  have hswap : (T.filter (fun p => ¬p.1 < p.2)).card =
      (T.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => Prod.swap p)
    · intro p hp
      simp only [T, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, hr⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, hsym _ _ hr⟩, by omega⟩
    · intro p _ q _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [T, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, hr⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, hsym _ _ hr⟩, by omega⟩
  have hs := card_filter_add_card_filter_not (s := T) (fun p => p.1 < p.2)
  rw [hswap, hlo] at hs
  change T.card = 2 * ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ rel p.1 p.2).card
  omega

#print axioms symmetric_source_pairs_factor_two

end LambertDigits.Poisson.Hits
