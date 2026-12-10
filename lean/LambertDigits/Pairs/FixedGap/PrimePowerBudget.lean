import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
# The prime-power budget of the progression modulus

This elementary estimate is the reason the cap-exception sum has cost
P+W rather than P times W.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), a finite sum of
integers at least two is at most their product. -/
theorem sumLeProductOfTwoLe {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, 2 ≤ f i) :
    (∑ i ∈ S, f i) ≤ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha2 : 2 ≤ f a := hf a (mem_insert_self a S)
    have hS : ∀ i ∈ S, 2 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    rcases S.eq_empty_or_nonempty with hEmpty | ⟨b, hb⟩
    · simp [hEmpty]
    · have hprod : 2 ≤ ∏ i ∈ S, f i :=
        (hS b hb).trans (single_le_prod (fun i hi => (by decide : 1 ≤ 2).trans (hS i hi)) hb)
      have hsum := ih hS
      calc
        f a + ∑ i ∈ S, f i ≤ f a + ∏ i ∈ S, f i := Nat.add_le_add_left hsum _
        _ ≤ _ := by nlinarith

/-- Paper: lem:sg-progressions (Lemma C.2), the exact prime-power
budget ∑_{p | W} p^{v_p(W)} ≤ W. -/
theorem modulusPrimePowerBudget {W : ℕ} (hW : 0 < W) :
    (∑ p ∈ W.primeFactors, p ^ W.factorization p) ≤ W := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hW.ne']
  apply sumLeProductOfTwoLe
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hfactor : 0 < W.factorization p :=
    hpPrime.factorization_pos_of_dvd hW.ne' (Nat.dvd_of_mem_primeFactors hp)
  exact hpPrime.two_le.trans (le_self_pow₀ hpPrime.one_le hfactor.ne')

/-- Paper: lem:sg-progressions (Lemma C.2), the real-valued form
used after progression normalization. -/
theorem modulusPrimePowerBudgetReal {W : ℕ} (hW : 0 < W) :
    (∑ p ∈ W.primeFactors, (p : ℝ) ^ W.factorization p) ≤ (W : ℝ) := by
  exact_mod_cast modulusPrimePowerBudget hW

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.modulusPrimePowerBudgetReal
