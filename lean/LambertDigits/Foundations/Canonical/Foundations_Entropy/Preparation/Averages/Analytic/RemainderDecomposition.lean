import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Definitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.HigherPrimePowerVariance
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ModulusPrimeVariance
import Mathlib.NumberTheory.PrimeCounting

/-! # Exact finite decomposition of the arithmetic remainder

The remainder in Proposition is split into large distinct prime divisors,
higher prime powers outside the progression modulus, and valuations of primes
dividing that modulus. All sums are finite and the equality is pointwise.
On the positive integers sampled in the paper, `natAbs` is the original natural
argument of the arithmetic function.
-/

open Finset

namespace LambertDigits.Averages

/-- The real-valued arithmetic remainder in Proposition, using the exact
small-prime cutoff and extending the natural argument by absolute value. On the
paper's positive progression this is precisely `R_r(n)` with input `n+r`.
-/
noncomputable def arithmeticRemainder (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (n : ℤ) : ℝ :=
  (f n.natAbs : ℝ) - primeDivisorSum
    ((⌊y⌋₊).primesLE.filter fun (p : ℕ) => ¬ p ∣ L) (fun p => (f p : ℝ)) n

/-- The valuation equals its distinct-prime indicator plus the higher-power
part.
-/
theorem primeValuation_eq_indicator_add_higher {p : ℕ} (hp : p.Prime) {n : ℤ}
    (hn : n ≠ 0) : (primeValuation p n : ℝ) =
      (if (p : ℤ) ∣ n then 1 else 0) + (higherPrimeValuation p n : ℝ) := by
  by_cases hd : (p : ℤ) ∣ n
  · have hv : 1 ≤ primeValuation p n := by
      exact (int_primePow_dvd_iff hp hn 1).mp (by simpa using hd)
    simp only [if_pos hd, higherPrimeValuation, Nat.cast_sub hv, Nat.cast_one]
    ring
  · have hv : primeValuation p n = 0 := by
      have hnot : ¬ 1 ≤ primeValuation p n := fun h => hd
        (by simpa using (int_primePow_dvd_iff hp hn 1).mpr h)
      omega
    simp only [if_neg hd, higherPrimeValuation, hv, Nat.cast_zero, Nat.zero_sub, add_zero]

/-- The complete-additive factorization formula may be summed over any finite
set containing all prime factors.
-/
theorem IsCompletelyAdditive.eq_sum_primeValuation {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) (P : Finset ℕ) (n : ℤ) (hn : n ≠ 0)
    (hP : n.natAbs.primeFactors ⊆ P) :
    (f n.natAbs : ℝ) = ∑ p ∈ P, (f p : ℝ) * (primeValuation p n : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (hf.eq_sum_primeFactors (Int.natAbs_ne_zero.mpr hn))
  have heq : (f n.natAbs : ℝ) =
      ∑ p ∈ n.natAbs.primeFactors, (f p : ℝ) * (primeValuation p n : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, primeValuation, mul_comm] using h
  rw [heq]
  apply sum_subset hP
  intro p _ hnot
  have hv : n.natAbs.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
  simp only [primeValuation, hv, Nat.cast_zero, mul_zero]

/-- A prime cutoff below the ambient cutoff is exactly the corresponding
filtered ambient prime set.
-/
theorem primesLE_filter_cutoff (K : ℕ) {y : ℝ} (hy : 0 ≤ y) (hyK : y ≤ K) :
    (⌊y⌋₊).primesLE = K.primesLE.filter fun (p : ℕ) => (p : ℝ) ≤ y := by
  ext p
  simp only [Nat.mem_primesLE, mem_filter]
  constructor
  · rintro ⟨hpy, hp⟩
    have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hpy
    exact ⟨⟨by exact_mod_cast hpy'.trans hyK, hp⟩, hpy'⟩
  · rintro ⟨⟨_, hp⟩, hpy⟩
    exact ⟨Nat.le_floor hpy, hp⟩

/-- The exact three-term decomposition of the paper's remainder over any
ambient prime cutoff containing the sample integer and the small-prime cutoff.
-/
theorem arithmeticRemainder_eq_three_parts {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    (L K : ℕ) (y : ℝ) (n : ℤ) (hn : n ≠ 0) (hnK : n.natAbs ≤ K)
    (hy : 0 ≤ y) (hyK : y ≤ K) :
    arithmeticRemainder f L y n =
      primeDivisorSum (K.primesLE.filter fun (p : ℕ) => y < (p : ℝ) ∧ ¬ p ∣ L)
        (fun p => (f p : ℝ)) n +
      (∑ p ∈ K.primesLE.filter (fun (p : ℕ) => ¬ p ∣ L),
        (f p : ℝ) * (higherPrimeValuation p n : ℝ)) +
      ∑ p ∈ K.primesLE.filter (fun (p : ℕ) => p ∣ L),
        (f p : ℝ) * (primeValuation p n : ℝ) := by
  have hP : n.natAbs.primeFactors ⊆ K.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hnK,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [arithmeticRemainder, hf.eq_sum_primeValuation K.primesLE n hn hP,
    primesLE_filter_cutoff K hy hyK]
  simp only [primeDivisorSum, filter_filter, sum_filter]
  rw [sub_eq_iff_eq_add]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primesLE hp
  have hv := primeValuation_eq_indicator_add_higher hprime hn
  by_cases hmod : p ∣ L <;> by_cases hsmall : (p : ℝ) ≤ y
  · simp only [hmod, hsmall, not_true_eq_false, and_false, if_false, if_true, zero_add,
      add_zero, not_lt_of_ge hsmall]
  · simp only [hmod, hsmall, not_true_eq_false, and_false, if_false, if_true, zero_add,
      add_zero]
  · simp only [hmod, hsmall, not_false_eq_true, and_self, false_and, if_false, if_true,
      add_zero, not_lt_of_ge hsmall]
    rw [hv]
    ring
  · have hlarge : y < (p : ℝ) := lt_of_not_ge hsmall
    simp only [hmod, hsmall, hlarge, not_false_eq_true, and_self, false_and, if_false,
      if_true, add_zero]
    rw [hv]
    ring

end LambertDigits.Averages
