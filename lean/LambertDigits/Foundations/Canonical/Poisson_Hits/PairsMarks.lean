import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess
import LambertDigits.Poisson.Hits.PairsSymmetry

/-!
# Unordered marked source pairs and factorial hit counts

The factor two in (3.52) is an exact finite counting identity. The sources
are strictly ordered, whereas the hit statistic counts both orders.
Both sources carry the same prescribed mark.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- Literal factor two for the shared marked collision definition. -/
theorem tau_ordered_pairs_factor_two (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (S : Finset ℕ) :
    (S.offDiag.filter fun p =>
      LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2 ∧
      LambertDigits.Digits.Laws.markU p.1 % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU p.2 % 2 ^ R = γ.val.val).card =
      2 * (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card := by
  let rel : ℕ → ℕ → Prop := fun p q =>
    LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧
      LambertDigits.Digits.Laws.markU p % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val
  let T := S.offDiag.filter fun p => rel p.1 p.2
  have hsym (p q : ℕ) (h : rel p q) : rel q p := ⟨h.1.symm, h.2.2, h.2.1⟩
  have hlo : T.filter (fun p => p.1 < p.2) = LambertDigits.Sieve.Shared.tauCollisionPairs R γ S := by
    ext p
    simp only [T, rel, LambertDigits.Sieve.Shared.tauCollisionPairs, mem_filter, mem_offDiag, mem_product]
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
  change T.card = 2 * (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card
  omega

/-- The total factorial hit count in an arbitrary finite family of
heights is bounded by twice the number of unordered source pairs. -/
theorem tau_factorial_hits_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (S H : Finset ℕ) :
    (∑ h ∈ H,
      (((S.filter fun n => LambertDigits.Digits.Laws.hTau n = h ∧
        LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val).card : ℝ) *
       (((S.filter fun n => LambertDigits.Digits.Laws.hTau n = h ∧
        LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val).card : ℝ) - 1))) ≤
      2 * (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card := by
  let T := S.filter fun n => LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val
  have hord :
      (T.offDiag.filter fun p => LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2).card =
      2 * (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card := by
    rw [← tau_ordered_pairs_factor_two R γ S]
    congr 1
    ext p
    simp only [T, mem_filter, mem_offDiag]
    tauto
  have hfiber (h : ℕ) :
      T.filter (fun n => LambertDigits.Digits.Laws.hTau n = h) =
      S.filter (fun n => LambertDigits.Digits.Laws.hTau n = h ∧
        LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val) := by
    ext n
    simp only [T, mem_filter]
    tauto
  have hn := LambertDigits.Arithmetic.Model.fiber_ordered_pairs_le T H LambertDigits.Digits.Laws.hTau
  rw [hord] at hn
  simp_rw [hfiber] at hn
  simp_rw [LambertDigits.Arithmetic.Model.nat_factorial_two_cast]
  exact_mod_cast hn

/-- Before normalization, the marked pair count is nonnegative. -/
theorem Ctau_nonneg (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ LambertDigits.Sieve.Shared.Ctau R γ u := by
  unfold LambertDigits.Sieve.Shared.Ctau
  positivity

#print axioms tau_ordered_pairs_factor_two
#print axioms tau_factorial_hits_le

end LambertDigits.Poisson.Hits
