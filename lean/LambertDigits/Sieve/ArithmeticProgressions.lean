import LambertDigits.Sieve.ProgressionComparison
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated

/-!
# Actual finite arithmetic progressions in ℤ

An arbitrary integer initial value and a positive natural common
difference generate exactly X consecutive terms. Identifying them with
their natural indices preserves every filtered count exactly, even for
negative terms. For primes, the sieve condition on the product is also
translated exactly into a hit at one of the offsets.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

set_option backward.isDefEq.respectTransparency false

def progressionsTerm (a : ℤ) (Q j : ℕ) : ℤ := a + (Q : ℤ) * (j : ℤ)

def progressionSet (a : ℤ) (Q X : ℕ) : Finset ℤ :=
  (Finset.range X).image (progressionsTerm a Q)

theorem progressionsTerm_injective (a : ℤ) (Q : ℕ) (hQ : 0 < Q) :
    Function.Injective (progressionsTerm a Q) := by
  intro j k hjk
  have hmul : (Q : ℤ) * (j : ℤ) = (Q : ℤ) * (k : ℤ) := by
    exact add_left_cancel hjk
  have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hcast := mul_left_cancel₀ hQ0 hmul
  exact_mod_cast hcast

theorem progression_set_card (a : ℤ) (Q X : ℕ) (hQ : 0 < Q) :
    (progressionSet a Q X).card = X := by
  rw [progressionSet,
    Finset.card_image_of_injective _ (progressionsTerm_injective a Q hQ),
    Finset.card_range]

theorem mem_progression_set (a : ℤ) (Q X : ℕ) (n : ℤ) :
    n ∈ progressionSet a Q X ↔ ∃ j < X, n = a + (Q : ℤ) * (j : ℤ) := by
  simp only [progressionSet, Finset.mem_image, Finset.mem_range, progressionsTerm]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, h.symm⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, h.symm⟩

/-- Every property of the actual terms is transferred to the entire index
range. No subprogression is selected or renormalized. -/
theorem filter_progression_set_card (a : ℤ) (Q X : ℕ) (hQ : 0 < Q)
    (F : ℤ → Prop) :
    ((progressionSet a Q X).filter F).card =
      ((Finset.range X).filter (fun j => F (progressionsTerm a Q j))).card := by
  rw [progressionSet, Finset.filter_image,
    Finset.card_image_of_injective _ (progressionsTerm_injective a Q hQ)]

/-- A prime divisor of an integer offset product hits at least one of its
factors. This also applies to zero and to negative factors. -/
theorem prime_divisor_product_iff {I : Type} [Fintype I]
    (h : I → ℤ) (n : ℤ) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ (∏ i, (n + h i)) ↔ ∃ i, (p : ℤ) ∣ n + h i := by
  simpa only [Finset.mem_univ, true_and] using
    (Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff
      (S := Finset.univ) (fun i => n + h i)

/-- The exact avoidance count from Lemma, rewritten in terms of indices.
-/
theorem sieve_progression_card_eq_index {I : Type} [Fintype I]
    (a : ℤ) (Q X : ℕ) (hQ : 0 < Q) (h : I → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((progressionSet a Q X).filter
      (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ (∏ i, (n + h i)))).card =
      ((Finset.range X).filter (fun j => ∀ p ∈ P,
        ¬ ∃ i, (p : ℤ) ∣ progressionsTerm a Q j + h i)).card := by
  rw [progressionSet, Finset.filter_image,
    Finset.card_image_of_injective _ (progressionsTerm_injective a Q hQ)]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  exact forall_congr' fun p => forall_congr' fun hp =>
    not_congr (prime_divisor_product_iff h (progressionsTerm a Q j) p (hP p hp))

#print axioms progression_set_card
#print axioms filter_progression_set_card
#print axioms prime_divisor_product_iff
#print axioms sieve_progression_card_eq_index

end LambertDigits.Sieve
