import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Profile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.GoodTupleCarry
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Literal omega and Omega exponent identities

The middle and far factors are actual prime divisors.  On regularity above
T, Omega has valuation one at every such prime.  The exact-core equality
therefore identifies its cardinality with the middle exponent in both cases.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

def smallPrimeSet (n T : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p ≤ T)

def smallDistinctCount (n T : ℕ) : ℕ := (smallPrimeSet n T).card

def smallTotalCount (n T : ℕ) : ℕ := ∑ p ∈ smallPrimeSet n T, n.factorization p

theorem cardDistinctFactors_eq_primeFactors_card (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors,
    List.card_toFinset]

theorem cardFactors_eq_primeFactors_sum (n : ℕ) :
    ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
  simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization]

theorem primeFactors_threeway_sum (n T z : ℕ) (hTz : T ≤ z) (g : ℕ → ℕ) :
    (∑ p ∈ n.primeFactors, g p) = (∑ p ∈ smallPrimeSet n T, g p) +
      (∑ p ∈ middleFactors n T z, g p) + (∑ p ∈ farFactors n z, g p) := by
  have h1 := sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ T) g
  have h2 := sum_filter_add_sum_filter_not (n.primeFactors.filter (fun p => ¬p ≤ T))
    (fun p => p ≤ z) g
  have hmid : (n.primeFactors.filter (fun p => ¬p ≤ T)).filter (fun p => p ≤ z) =
      middleFactors n T z := by simp only [filter_filter, not_le, middleFactors]
  have hfar : (n.primeFactors.filter (fun p => ¬p ≤ T)).filter (fun p => ¬p ≤ z) =
      farFactors n z := by
    ext p
    simp only [mem_filter, farFactors, not_le]
    constructor
    · rintro ⟨⟨hp, _⟩, hz⟩
      exact ⟨hp, hz⟩
    · rintro ⟨hp, hz⟩
      exact ⟨⟨hp, lt_of_le_of_lt hTz hz⟩, hz⟩
  rw [hmid, hfar] at h2
  change (∑ p ∈ smallPrimeSet n T, g p) + _ = _ at h1
  omega

theorem omega_split (n T z : ℕ) (hTz : T ≤ z) :
    ArithmeticFunction.cardDistinctFactors n = smallDistinctCount n T +
      (middleFactors n T z).card + (farFactors n z).card := by
  have h := primeFactors_threeway_sum n T z hTz (fun _ => 1)
  simpa only [sum_const, smul_eq_mul, mul_one,
    ← cardDistinctFactors_eq_primeFactors_card, smallDistinctCount] using h

theorem Omega_split (n T z : ℕ) (hTz : T ≤ z) (hreg : regularAbove n T) :
    ArithmeticFunction.cardFactors n = smallTotalCount n T +
      (middleFactors n T z).card + (farFactors n z).card := by
  rw [cardFactors_eq_primeFactors_sum, primeFactors_threeway_sum n T z hTz]
  have hm : (∑ p ∈ middleFactors n T z, n.factorization p) = (middleFactors n T z).card := by
    calc
      _ = ∑ _p ∈ middleFactors n T z, 1 := by
        apply sum_congr rfl
        intro p hp
        exact hreg p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1
      _ = _ := by simp
  have hf : (∑ p ∈ farFactors n z, n.factorization p) = (farFactors n z).card := by
    calc
      _ = ∑ _p ∈ farFactors n z, 1 := by
        apply sum_congr rfl
        intro p hp
        exact hreg p (mem_filter.mp hp).1 (by have hz := (mem_filter.mp hp).2; omega)
      _ = _ := by simp
  rw [hm, hf]
  rfl

theorem omega_split_exactCore {n T z : ℕ} {d : Finset ℕ}
    (hn : n ≠ 0) (hTz : T ≤ z) (hreg : regularAbove n T)
    (hd : exactCore (middleWindow T z) n = some d) :
    ArithmeticFunction.cardDistinctFactors n = smallDistinctCount n T + d.card +
      (farFactors n z).card := by
  have he : d = middleFactors n T z :=
    Option.some.inj (hd.symm.trans (exactCore_middle_eq hn hreg))
  rw [he]
  exact omega_split n T z hTz

theorem Omega_split_exactCore {n T z : ℕ} {d : Finset ℕ}
    (hn : n ≠ 0) (hTz : T ≤ z) (hreg : regularAbove n T)
    (hd : exactCore (middleWindow T z) n = some d) :
    ArithmeticFunction.cardFactors n = smallTotalCount n T + d.card +
      (farFactors n z).card := by
  have he : d = middleFactors n T z :=
    Option.some.inj (hd.symm.trans (exactCore_middle_eq hn hreg))
  rw [he]
  exact Omega_split n T z hTz hreg

end LambertDigits.Digits.Foundation.Resonant
