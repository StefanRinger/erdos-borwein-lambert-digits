import LambertDigits.Thin.Weights
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Associated

/-! # The exact Euler-product identity for the CRT weight ψ -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- Euler's product formula in the real quotient form n/φ(n). -/
theorem nat_div_totient_eq_prime_weight {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hφ : (Nat.totient n : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hpred (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Nat.cast_one]
  have hprod : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := Finset.prod_congr rfl hpred
  have hE := congrArg (fun m : ℕ => (m : ℝ)) (Nat.totient_mul_prod_primeFactors n)
  push_cast at hE
  rw [hprod] at hE
  have hden : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff hφ hden).mpr
  nlinarith only [hE]

theorem primeFactors_smallPrimeProduct (z : ℕ) :
    (smallPrimeProduct z).primeFactors = smallPrimes z := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpP, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q, hq, hpq⟩ := (hpP.prime.dvd_finsetProd_iff id).mp hpdvd
    have hqP := (mem_smallPrimes.mp hq).1
    exact mem_smallPrimes.mpr
      ⟨hpP, (Nat.le_of_dvd hqP.pos hpq).trans (mem_smallPrimes.mp hq).2⟩
  · intro hp
    exact Nat.mem_primeFactors.mpr
      ⟨(mem_smallPrimes.mp hp).1, dvd_smallPrimeProduct hp, (smallPrimeProduct_pos z).ne'⟩

theorem primeFactors_gcd_smallPrimeProduct (z : ℕ) {g : ℕ} (hg : 0 < g) :
    (Nat.gcd (smallPrimeProduct z) g).primeFactors =
      (smallPrimes z).filter (fun p => p ∣ g) := by
  rw [Nat.primeFactors_gcd (smallPrimeProduct_pos z).ne' hg.ne', primeFactors_smallPrimeProduct]
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨fun hp => ⟨hp.1, hp.2.2.1⟩,
    fun hp => ⟨hp.1, (mem_smallPrimes.mp hp.1).1, hp.2, hg.ne'⟩⟩

/-- The exact identity needed in (K4), without a squarefree side condition. -/
theorem gcd_smallPrimeProduct_div_totient_eq_weight (z : ℕ) {g : ℕ} (hg : 0 < g) :
    (Nat.gcd (smallPrimeProduct z) g : ℝ) /
      (Nat.totient (Nat.gcd (smallPrimeProduct z) g) : ℝ) = smallPrimeWeight z g := by
  rw [nat_div_totient_eq_prime_weight (Nat.gcd_pos_of_pos_right _ hg),
    primeFactors_gcd_smallPrimeProduct z hg]
  rfl

end LambertDigits.Thin
