import LambertDigits.Primes.Shifted.TruncatedOmega
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The positive convolution for upper prime-factor moments

`lem:ew`: when `z ≥ 1`, the truncated weight is the divisor sum
of a nonnegative multiplicative function. This gives bounds for actual
finite prefixes, not only complete periodic means.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The arithmetic function associated with the truncated weight. -/
def truncatedOmegaAF (z : ℝ) (T : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else truncatedOmegaWeight z T n, by simp⟩

@[simp] theorem truncatedOmegaAF_apply {z : ℝ} {T n : ℕ} (hn : n ≠ 0) :
    truncatedOmegaAF z T n = truncatedOmegaWeight z T n := if_neg hn

theorem truncatedOmegaAF_multiplicative (z : ℝ) (T : ℕ) :
    (truncatedOmegaAF z T).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [truncatedOmegaAF, truncatedOmegaWeight], ?_⟩
  intro m n hm hn _
  simp only [truncatedOmegaAF_apply (mul_ne_zero hm hn),
    truncatedOmegaAF_apply hm, truncatedOmegaAF_apply hn]
  exact truncatedOmegaWeight_mul z T hm hn

/-- The nonnegative divisor increment used in the upper moment. -/
def omegaIncrement (z : ℝ) (T : ℕ) : ArithmeticFunction ℝ :=
  truncatedOmegaAF z T * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem omegaIncrement_multiplicative (z : ℝ) (T : ℕ) :
    (omegaIncrement z T).IsMultiplicative :=
  (truncatedOmegaAF_multiplicative z T).mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem omegaIncrement_mul_zeta (z : ℝ) (T : ℕ) :
    omegaIncrement z T * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      truncatedOmegaAF z T := by
  rw [omegaIncrement, mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

/-- `lem:ew`: the exact positive divisor convolution identity.
-/
theorem truncatedOmegaWeight_eq_sum_increment (z : ℝ) (T : ℕ) {n : ℕ} (hn : n ≠ 0) :
    truncatedOmegaWeight z T n = ∑ d ∈ n.divisors, omegaIncrement z T d := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, omegaIncrement_mul_zeta,
    truncatedOmegaAF_apply hn]

@[simp] theorem omegaIncrement_one (z : ℝ) (T : ℕ) : omegaIncrement z T 1 = 1 :=
  (omegaIncrement_multiplicative z T).1

theorem smallOmega_prime_pow (T : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    smallOmega T (p ^ k) = k * (if p ≤ T then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, smallOmega_mul T (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih,
      smallOmega_prime T hp]
    ring

theorem truncatedOmegaAF_prime_pow (z : ℝ) (T : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    truncatedOmegaAF z T (p ^ k) = (if p ≤ T then z else 1) ^ k := by
  rw [truncatedOmegaAF_apply (pow_ne_zero _ hp.ne_zero), truncatedOmegaWeight,
    smallOmega_prime_pow T hp]
  split_ifs <;> simp

theorem omegaIncrement_prime_pow_succ (z : ℝ) (T : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    omegaIncrement z T (p ^ (k + 1)) =
      ((if p ≤ T then z else 1) - 1) * (if p ≤ T then z else 1) ^ k := by
  have hsum (j : ℕ) : (∑ i ∈ range (j + 1), omegaIncrement z T (p ^ i)) =
      (if p ≤ T then z else 1) ^ j := by
    rw [← Nat.sum_divisors_prime_pow hp, ← ArithmeticFunction.coe_mul_zeta_apply,
      omegaIncrement_mul_zeta, truncatedOmegaAF_prime_pow z T hp]
  have h0 := hsum k
  have h1 := hsum (k + 1)
  rw [sum_range_succ] at h1
  rw [h0, pow_succ (if p ≤ T then z else 1)] at h1
  nlinarith

/-- `lem:ew`: all divisor increments are nonnegative for the upper parameter.
-/
theorem omegaIncrement_nonneg {z : ℝ} (hz : 1 ≤ z) (T n : ℕ) :
    0 ≤ omegaIncrement z T n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [(omegaIncrement_multiplicative z T).multiplicative_factorization _ hn,
    Finsupp.prod]
  apply prod_nonneg
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rcases Nat.eq_zero_or_pos (n.factorization p) with he | he
  · simp [he]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hk, omegaIncrement_prime_pow_succ z T hp']
    split_ifs <;> positivity

/-- `lem:ew`: the genuine positive-prefix mean is bounded by the reciprocal increments.
-/
theorem truncatedOmegaWeight_upper_mean_reciprocal {z : ℝ} (hz : 1 ≤ z) (T X : ℕ) :
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
      (X : ℝ) * ∑ d ∈ Icc 1 X, omegaIncrement z T d / d := by
  have hid : (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) =
      ∑ n ∈ Icc 1 X, (omegaIncrement z T * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    apply sum_congr rfl
    intro n hn
    rw [omegaIncrement_mul_zeta, truncatedOmegaAF_apply (Nat.ne_of_gt (mem_Icc.mp hn).1)]
  rw [hid, show Icc 1 X = Ioc 0 X by ext n; simp; omega,
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have hfloor : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
  calc
    omegaIncrement z T d * ((X / d : ℕ) : ℝ) ≤
        omegaIncrement z T d * ((X : ℝ) / d) :=
      mul_le_mul_of_nonneg_left hfloor (omegaIncrement_nonneg hz T d)
    _ = _ := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.omegaIncrement_multiplicative
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_eq_sum_increment
#print axioms LambertDigits.Primes.Shifted.omegaIncrement_prime_pow_succ
#print axioms LambertDigits.Primes.Shifted.omegaIncrement_nonneg
#print axioms LambertDigits.Primes.Shifted.truncatedOmegaWeight_upper_mean_reciprocal
