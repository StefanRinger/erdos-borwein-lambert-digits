import LambertDigits.Rates.FactorWeight
import Mathlib.Data.Nat.Factorization.Basic

/-! # The truncated number of prime factors

`lem:ew` uses the full multiplicities of primes at most the cutoff.
All identities below concern ordinary positive integers, not residues.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: prime factors at most `T`, counted with multiplicity.
-/
def smallOmega (T n : ℕ) : ℕ := ∑ p ∈ T.primesLE, n.factorization p

/-- `lem:ew`: the ordinary truncated prime-factor weight.
-/
def truncatedOmegaWeight (z : ℝ) (T n : ℕ) : ℝ := z ^ smallOmega T n

@[simp] theorem smallOmega_one (T : ℕ) : smallOmega T 1 = 0 := by
  simp [smallOmega]

@[simp] theorem smallOmega_zero (T : ℕ) : smallOmega T 0 = 0 := by
  simp [smallOmega]

theorem smallOmega_mul (T : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smallOmega T (m * n) = smallOmega T m + smallOmega T n := by
  simp [smallOmega, Nat.factorization_mul hm hn, Finsupp.add_apply, sum_add_distrib]

theorem smallOmega_le_of_dvd (T : ℕ) {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    smallOmega T d ≤ smallOmega T n := by
  apply sum_le_sum
  intro p hp
  exact (Nat.factorization_le_iff_dvd (by intro hd; subst d; exact hn (by simpa using hdn)) hn).mpr hdn p

theorem smallOmega_mono_cutoff {T U : ℕ} (hTU : T ≤ U) (n : ℕ) :
    smallOmega T n ≤ smallOmega U n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpT, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpT.trans hTU, hprime⟩
  · intro p hp hp'
    exact Nat.zero_le _

theorem smallOmega_le_cardFactors (T n : ℕ) :
    smallOmega T n ≤ cardFactors n := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum]
  unfold smallOmega
  have hle : (∑ p ∈ T.primesLE, n.factorization p) ≤
      ∑ p ∈ T.primesLE ∪ n.factorization.support, n.factorization p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have heq : (∑ p ∈ n.factorization.support, n.factorization p) =
      ∑ p ∈ T.primesLE ∪ n.factorization.support, n.factorization p := by
    apply sum_subset subset_union_right
    intro p hp hp'
    exact Finsupp.notMem_support_iff.mp hp'
  rwa [← heq] at hle

theorem smallOmega_eq_cardFactors {T n : ℕ} (hnT : n ≤ T) :
    smallOmega T n = cardFactors n := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum]
  unfold smallOmega
  symm
  apply sum_subset
  · intro p hp
    have hp' : p ∈ n.primeFactors := by simpa only [Nat.support_factorization] using hp
    obtain ⟨hprime, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp'
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans hnT, hprime⟩
  · intro p hp hp'
    exact Finsupp.notMem_support_iff.mp hp'

@[simp] theorem smallOmega_prime (T : ℕ) {p : ℕ} (hp : p.Prime) :
    smallOmega T p = if p ≤ T then 1 else 0 := by
  simp [smallOmega, hp.factorization, Finsupp.single_apply, Nat.mem_primesLE, hp]

theorem truncatedOmegaWeight_nonneg {z : ℝ} (hz : 0 ≤ z) (T n : ℕ) :
    0 ≤ truncatedOmegaWeight z T n := pow_nonneg hz _

theorem truncatedOmegaWeight_mul (z : ℝ) (T : ℕ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    truncatedOmegaWeight z T (m * n) =
      truncatedOmegaWeight z T m * truncatedOmegaWeight z T n := by
  rw [truncatedOmegaWeight, smallOmega_mul T hm hn, pow_add]
  rfl

theorem truncatedOmegaWeight_le_of_dvd {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (T : ℕ) {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    truncatedOmegaWeight z T n ≤ truncatedOmegaWeight z T d :=
  pow_le_pow_of_le_one hz0 hz1 (smallOmega_le_of_dvd T hn hdn)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.smallOmega_mul
#print axioms LambertDigits.Primes.Shifted.smallOmega_le_of_dvd
#print axioms LambertDigits.Primes.Shifted.smallOmega_mono_cutoff
#print axioms LambertDigits.Primes.Shifted.smallOmega_le_cardFactors
#print axioms LambertDigits.Primes.Shifted.smallOmega_eq_cardFactors
#print axioms LambertDigits.Primes.Shifted.smallOmega_prime
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_mul
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_le_of_dvd
