import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ExponentSplit

/-!
# Elementary arithmetic bounds for the far-prime and carry arguments

Two distinct primes above Y cannot divide a positive n ≤ Y².  Hence the
far-prime count is at most one plus the literal medium-prime divisibility
count.  The coefficient bounds `2^omega(n) ≤ n` and `2^Omega(n) ≤ n` are
proved from the prime factorization, not from a summatory estimate.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem farFactors_card_le_one {n Y : ℕ} (hn : n ≠ 0) (hsize : n ≤ Y ^ 2) :
    (farFactors n Y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra hne
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  have hpnd := (Nat.mem_primeFactors_of_ne_zero hn).mp hp'.1
  have hqnd := (Nat.mem_primeFactors_of_ne_zero hn).mp hq'.1
  have hcop := (Nat.coprime_primes hpnd.1 hqnd.1).mpr hne
  have hd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpnd.2 hqnd.2
  have hle : p * q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have hpY : Y < p := hp'.2
  have hqY : Y < q := hq'.2
  nlinarith

theorem farFactors_card_le_medium_plus_one {n z Y : ℕ}
    (hn : n ≠ 0) (hsize : n ≤ Y ^ 2) :
    (farFactors n z).card ≤ 1 + primeCountIn (middleWindow z Y) n := by
  have hs : farFactors n z ⊆
      ((middleWindow z Y).filter (fun p => p ∣ n)) ∪ farFactors n Y := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpd := (Nat.mem_primeFactors_of_ne_zero hn).mp hp'.1
    by_cases hpY : p ≤ Y
    · apply mem_union_left
      apply mem_filter.mpr
      constructor
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.2, hpY⟩, hpd.1⟩
      · exact hpd.2
    · apply mem_union_right
      exact mem_filter.mpr ⟨hp'.1, by omega⟩
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hf := farFactors_card_le_one hn hsize
  change _ ≤ 1 + (((middleWindow z Y).filter (fun p => p ∣ n)).card)
  omega

theorem two_pow_Omega_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [cardFactors_eq_primeFactors_sum, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun p hp => Nat.zero_le _)
      intro p hp
      exact Nat.pow_le_pow_left ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.two_le _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

theorem omega_le_Omega (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n ≤ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

theorem two_pow_omega_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (omega_le_Omega n)).trans (two_pow_Omega_le hn)

end LambertDigits.Digits.Foundation.Resonant
