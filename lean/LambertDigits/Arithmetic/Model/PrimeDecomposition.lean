import LambertDigits.Arithmetic.Model.Array
import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact decomposition of distinct prime factors

The small-prime part is gcd(Q,n+t); the remainder variable counts only
primes above the middle window. For ω the identity needs no assumption
about squares of large primes. The paper's deletion rules are unaffected.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

theorem small_partial_quotient_prime_factors {Q n d P : ℕ}
    (hQ : Q ≠ 0) (hn : n ≠ 0) (hd : 0 < d)
    (hdQ : d ∣ Q) (hdn : d ∣ n)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ Q / d) :
    (Nat.gcd Q n / d).primeFactors = (n / d).primeFactors.filter (· ≤ P) := by
  have hQd : Q / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hdQ) hd)
  have hnd : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd)
  rw [← Nat.gcd_div hdQ hdn, Nat.primeFactors_gcd hQd hnd]
  ext p
  simp only [mem_inter, mem_filter]
  constructor
  · rintro ⟨hpQ, hpn⟩
    exact ⟨hpn, honly p (Nat.prime_of_mem_primeFactors hpQ)
      ((Nat.dvd_of_mem_primeFactors hpQ).trans (Nat.div_dvd_of_dvd hdQ))⟩
  · rintro ⟨hpn, hpP⟩
    have hp := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hp.mem_primeFactors (hcover p hp hpP) hQd, hpn⟩

theorem omega_div_small_large {Q n d P : ℕ}
    (hQ : Q ≠ 0) (hn : n ≠ 0) (hd : 0 < d)
    (hdQ : d ∣ Q) (hdn : d ∣ n) (hdP : d ≤ P)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ Q / d) :
    omega (n / d) = omega (Nat.gcd Q n / d) + (largePrimeFactors P n).card := by
  rw [omega_div_split hn hd hdn hdP, array_omega_eq_card,
    small_partial_quotient_prime_factors hQ hn hd hdQ hdn honly hcover]
  exact Nat.add_comm _ _

theorem large_prime_factors_window {P n : ℕ} (hn : n ≠ 0)
    {U : ℝ} (hPU : (P : ℝ) ≤ U) :
    (largePrimeFactors P n).card =
      ((((⌊U⌋₊).primesLE.filter fun p => P < p).filter fun p => p ∣ n).card) +
      (n.primeFactors.filter fun p : ℕ => U < (p : ℝ)).card := by
  have hU : 0 ≤ U := (Nat.cast_nonneg P).trans hPU
  have hlow : (largePrimeFactors P n).filter (fun p : ℕ => (p : ℝ) ≤ U) =
      ((⌊U⌋₊).primesLE.filter fun p => P < p).filter fun p => p ∣ n := by
    ext p
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    rw [Nat.le_floor_iff hU]
    aesop
  have hhigh : (largePrimeFactors P n).filter (fun p : ℕ => ¬(p : ℝ) ≤ U) =
      n.primeFactors.filter (fun p : ℕ => U < (p : ℝ)) := by
    ext p
    simp only [largePrimeFactors, mem_filter, not_le]
    constructor
    · rintro ⟨⟨hp, _⟩, hpU⟩
      exact ⟨hp, hpU⟩
    · rintro ⟨hp, hpU⟩
      have hPp : P < p := by exact_mod_cast hPU.trans_lt hpU
      exact ⟨⟨hp, hPp⟩, hpU⟩
  have h := card_filter_add_card_filter_not (s := largePrimeFactors P n)
    (fun p : ℕ => (p : ℝ) ≤ U)
  rw [hlow, hhigh] at h
  exact h.symm

namespace PaperParameter

theorem prime_dvd_Q_le_P (Y : ℝ) {p : ℕ} (hp : p.Prime) (hpQ : p ∣ Q Y) :
    p ≤ P Y := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff
    (fun q => q ^ exponentQ Y q)).mp hpQ
  have hqprime := (Nat.mem_primesLE.mp hq).2
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp
    (hp.dvd_of_dvd_pow hpq)
  exact heq ▸ (Nat.mem_primesLE.mp hq).1

theorem omega_decomposition (Y : ℝ) (s : Fin (Q Y)) (n t d : ℕ)
    (hnt : n + t ≠ 0) (hd : 0 < d) (hdQ : d ∣ Q Y)
    (hdnt : d ∣ n + t) (hdP : d ≤ P Y)
    (hn : n % Q Y = s.val)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y) :
    omega ((n + t) / d) = omega (smallPartial Y s t / d) +
      meanCount Y n t + remainderCount Y n t := by
  rw [omega_div_small_large (Q_pos Y).ne' hnt hd hdQ hdnt hdP
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ) hcover]
  rw [small_partial_eq_sample Y s n t hn, large_prime_factors_window hnt hPU]
  simp only [meanCount, meanPrimes, remainderCount, min_eq_right hrest]
  omega

end PaperParameter

#print axioms PaperParameter.omega_decomposition

end LambertDigits.Arithmetic.Model
