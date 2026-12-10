import LambertDigits.Primes.Shifted.TruncatedOmega

/-! # The complete small-prime part of a positive integer

All prime-power multiplicities at or below the cutoff are retained.
The remaining quotient has no prime divisor in that window.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped Classical BigOperators

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the full smooth part at an integer cutoff.
-/
def smoothPart (T n : ℕ) : ℕ := ∏ p ∈ T.primesLE, p ^ n.factorization p

/-- The smooth part is always positive, including the totalized value at zero. -/
theorem smoothPart_pos (T n : ℕ) : 0 < smoothPart T n := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _

/-- The complete valuation at a small prime is retained and every other
prime valuation vanishes. -/
theorem smoothPart_factorization (T n p : ℕ) :
    (smoothPart T n).factorization p =
      if p ∈ T.primesLE then n.factorization p else 0 := by
  rw [smoothPart, Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  trans ∑ q ∈ T.primesLE, if q = p then n.factorization q else 0
  · apply sum_congr rfl
    intro q hq
    rw [(Nat.prime_of_mem_primesLE hq).factorization_pow]
    simp only [Finsupp.single_apply, eq_comm]
  · simp

/-- The smooth part divides every positive original integer. -/
theorem smoothPart_dvd (T : ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPart T n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (smoothPart_pos T n).ne' hn).mp
  intro p
  rw [smoothPart_factorization]
  split_ifs <;> omega

/-- The smooth part does not exceed a positive original integer. -/
theorem smoothPart_le (T : ℕ) {n : ℕ} (hn : 0 < n) : smoothPart T n ≤ n :=
  Nat.le_of_dvd hn (smoothPart_dvd T hn.ne')

/-- The smooth part has precisely the original small prime factors. -/
theorem prime_dvd_smoothPart_iff {T n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpT : p ≤ T) : p ∣ smoothPart T n ↔ p ∣ n := by
  rw [hp.dvd_iff_one_le_factorization (smoothPart_pos T n).ne',
    hp.dvd_iff_one_le_factorization hn, smoothPart_factorization,
    if_pos (Nat.mem_primesLE.mpr ⟨hpT, hp⟩)]

/-- Every prime factor of the smooth part belongs to the prescribed window. -/
theorem smoothPart_mem_factoredNumbers (T n : ℕ) :
    smoothPart T n ∈ Nat.factoredNumbers T.primesLE := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hpd
  by_contra hpT
  have hh := (hp.dvd_iff_one_le_factorization (smoothPart_pos T n).ne').mp hpd
  rw [smoothPart_factorization, if_neg hpT] at hh
  omega

/-- `lem:shifted-omega`: the number of prime factors of the
smooth part is the original truncated number of prime factors.
-/
theorem cardFactors_smoothPart (T n : ℕ) :
    cardFactors (smoothPart T n) = smallOmega T n := by
  have hp0 : (∏ p ∈ T.primesLE, p ^ n.factorization p) ≠ 0 :=
    (smoothPart_pos T n).ne'
  rw [Finset.prod_eq_multiset_prod] at hp0
  unfold smoothPart smallOmega
  rw [Finset.prod_eq_multiset_prod, cardFactors_multiset_prod hp0, Multiset.map_map]
  change (∑ p ∈ T.primesLE, cardFactors (p ^ n.factorization p)) = _
  apply sum_congr rfl
  intro p hp
  exact cardFactors_apply_prime_pow (Nat.prime_of_mem_primesLE hp)

/-- Restriction to the smooth part cannot increase the full prime-factor count. -/
theorem cardFactors_smoothPart_le (T n : ℕ) :
    cardFactors (smoothPart T n) ≤ cardFactors n := by
  rw [cardFactors_smoothPart]
  exact smallOmega_le_cardFactors T n

/-- The quotient by the complete smooth part is positive. -/
theorem roughPart_pos (T : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < n / smoothPart T n := Nat.div_pos (smoothPart_le T hn) (smoothPart_pos T n)

/-- `lem:shifted-omega`: the complementary quotient is free
of every prime at or below the smoothness cutoff.
-/
theorem prime_not_dvd_roughPart {T n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpT : p ≤ T) : ¬ p ∣ n / smoothPart T n := by
  rw [hp.dvd_iff_one_le_factorization (roughPart_pos T hn).ne',
    Nat.factorization_div (smoothPart_dvd T hn.ne'), Finsupp.tsub_apply,
    smoothPart_factorization, if_pos (Nat.mem_primesLE.mpr ⟨hpT, hp⟩), tsub_self]
  omega

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.smoothPart_pos
#print axioms LambertDigits.Primes.Shifted.smoothPart_factorization
#print axioms LambertDigits.Primes.Shifted.smoothPart_dvd
#print axioms LambertDigits.Primes.Shifted.smoothPart_le
#print axioms LambertDigits.Primes.Shifted.prime_dvd_smoothPart_iff
#print axioms LambertDigits.Primes.Shifted.smoothPart_mem_factoredNumbers
#print axioms LambertDigits.Primes.Shifted.cardFactors_smoothPart
#print axioms LambertDigits.Primes.Shifted.cardFactors_smoothPart_le
#print axioms LambertDigits.Primes.Shifted.roughPart_pos
#print axioms LambertDigits.Primes.Shifted.prime_not_dvd_roughPart
