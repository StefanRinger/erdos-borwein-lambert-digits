import LambertDigits.Primes.ShortSums.PrimeFamily
import LambertDigits.Primes.ShortSums.PowerSumsJacobi

/-!
# Selecting a nonsingular prime from the family

A product of all ordered coordinate differences avoids logarithms and
counting triangular pairs. The prime family has `k^3` elements;
the contradiction uses only products and `k`-th powers.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Too many large distinct prime divisors are incompatible
with a power bound for a positive natural number. -/
theorem exists_prime_not_dvd_of_power_bound {N d k t : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hbound : d ≤ N ^ t)
    (P : Finset ℕ) (hP : P.Nonempty) (hcard : t * k ≤ P.card)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    ∃ p ∈ P, ¬p ∣ d := by
  classical
  by_contra hnone
  have hall : ∀ p ∈ P, p ∣ d := by simpa only [not_exists, not_and, not_not] using hnone
  have hsub : P ⊆ d.primeFactors := by
    intro p hp
    exact (hprime p hp).mem_primeFactors (hall p hp) hd.ne'
  have hprod_dvd : (∏ p ∈ P, p) ∣ d :=
    (Finset.prod_dvd_prod_of_subset P d.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd d)
  have hprod_le : (∏ p ∈ P, p) ≤ N ^ t := (Nat.le_of_dvd hd hprod_dvd).trans hbound
  have hlt : N ^ P.card < (∏ p ∈ P, p) ^ k := by
    have h := Finset.prod_lt_prod_of_nonempty₀ (s := P)
      (fun _ _ => hN) (fun p hp => hlarge p hp) hP
    simpa only [Finset.prod_const, Finset.prod_pow] using h
  have hupper : (∏ p ∈ P, p) ^ k ≤ N ^ P.card := by
    calc
      (∏ p ∈ P, p) ^ k ≤ (N ^ t) ^ k := Nat.pow_le_pow_left hprod_le k
      _ = N ^ (t * k) := (pow_mul _ _ _).symm
      _ ≤ N ^ P.card := Nat.pow_le_pow_right hN hcard
  exact (not_lt_of_ge hupper) hlt

/-- Natural-number separation product with both orders of each pair. -/
def separationProduct {k : ℕ} (x : Fin k → ℤ) : ℕ :=
  ∏ i : Fin k, ∏ j : Fin k, if i = j then 1 else (x i - x j).natAbs

theorem separationProduct_pos {k : ℕ} (x : Fin k → ℤ)
    (hx : Function.Injective x) : 0 < separationProduct x := by
  classical
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · exact zero_lt_one
  · apply Int.natAbs_pos.mpr
    exact sub_ne_zero.mpr (fun h => hij (hx h))

theorem separationProduct_le {k N : ℕ} (hN : 1 ≤ N) (x : Fin k → ℤ)
    (hx : ∀ i j, (x i - x j).natAbs ≤ N) : separationProduct x ≤ N ^ (k * k) := by
  classical
  calc
    separationProduct x ≤ ∏ _i : Fin k, ∏ _j : Fin k, N := by
      apply Finset.prod_le_prod'
      intro i _
      apply Finset.prod_le_prod'
      intro j _
      split_ifs
      · exact hN
      · exact hx i j
    _ = N ^ (k * k) := by simp [← pow_mul]

theorem injective_mod_of_not_dvd_separationProduct {p k : ℕ} (x : Fin k → ℤ)
    (hp : ¬p ∣ separationProduct x) : Function.Injective (fun i => (x i : ZMod p)) := by
  classical
  intro i j hij
  by_contra hne
  have hz : ((x i - x j : ℤ) : ZMod p) = 0 := by simp [hij]
  have hd : p ∣ (x i - x j).natAbs := Int.natCast_dvd.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
  apply hp
  have h1 : (x i - x j).natAbs ∣
      ∏ j' : Fin k, if i = j' then 1 else (x i - x j').natAbs := by
    have h := Finset.dvd_prod_of_mem
      (fun j' : Fin k => if i = j' then 1 else (x i - x j').natAbs) (Finset.mem_univ j)
    simpa only [if_neg hne] using h
  exact hd.trans (h1.trans (Finset.dvd_prod_of_mem
    (fun i' : Fin k => ∏ j' : Fin k, if i' = j' then 1 else (x i' - x j').natAbs)
    (Finset.mem_univ i)))

/-- A family of `k³` sufficiently large primes contains a nonsingular
prime for every tuple of distinct coordinates. -/
theorem exists_nonsingular_prime_in_family {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (x : Fin k → ℤ) (hx : Function.Injective x)
    (hdiff : ∀ i j, (x i - x j).natAbs ≤ N)
    (P : Finset ℕ) (hcard : P.card = k ^ 3)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    ∃ p ∈ P, Function.Injective (fun i => (x i : ZMod p)) := by
  have hP : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨p, hp, hpd⟩ := exists_prime_not_dvd_of_power_bound
    (by omega : 0 < N) (separationProduct_pos x hx) (separationProduct_le hN x hdiff)
    P hP (by rw [hcard]; simp [pow_succ]) hprime hlarge
  exact ⟨p, hp, injective_mod_of_not_dvd_separationProduct x hpd⟩

end LambertDigits.Primes.ShortSums
