import LambertDigits.Pairs.EqualValues.Assumptions
import LambertDigits.Arithmetic.Model.Moment

/-! # The finite linear mean of the arithmetic EPS weight

Written proof, the relevant section. The divisor coefficients have only the local values
`1`, `B/p`, `0`, `0`,.... The reciprocal Euler factor is therefore
`1 + B/p²`, and the existing elementary sum of reciprocal squares suffices.
-/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues
open LambertDigits.Arithmetic.Model

def weightIncrement (B : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => B / (p : ℝ)
  | _ + 2 => 0

def weightDivisorAF (B : ℝ) : ArithmeticFunction ℝ :=
  momentProfileAF (weightIncrement B)

theorem weightIncrement_nonneg {B : ℝ} (hB : 0 ≤ B) (p v : ℕ) :
    0 ≤ weightIncrement B p v := by
  cases v with
  | zero => norm_num [weightIncrement]
  | succ v =>
      cases v with
      | zero => exact div_nonneg hB (Nat.cast_nonneg p)
      | succ v => simp [weightIncrement]

theorem weightDivisorAF_nonneg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ weightDivisorAF B n :=
  momentProfileAF_nonneg (weightIncrement B) (weightIncrement_nonneg hB) n

theorem sum_weightIncrement (B : ℝ) (p m : ℕ) :
    (∑ v ∈ range (m + 2), weightIncrement B p v) = 1 + B / (p : ℝ) := by
  induction m with
  | zero => simp [weightIncrement, sum_range_succ]
  | succ m ih =>
      rw [sum_range_succ, ih]
      simp [weightIncrement]

theorem weightIncrement_reciprocal_sum {B : ℝ} (hB : 0 ≤ B)
    (p m : ℕ) :
    (∑ v ∈ range (m + 1), weightIncrement B p v / (p : ℝ) ^ v) ≤
      1 + B / (p : ℝ) ^ 2 := by
  cases m with
  | zero =>
      simp only [Nat.zero_add, sum_range_one, weightIncrement, pow_zero, div_one]
      exact le_add_of_nonneg_right (div_nonneg hB (sq_nonneg _))
  | succ m =>
      have heq : ∀ m : ℕ,
          (∑ v ∈ range (m + 2), weightIncrement B p v / (p : ℝ) ^ v) =
            1 + B / (p : ℝ) ^ 2 := by
        intro m
        induction m with
        | zero =>
            simp only [sum_range_succ, sum_range_zero, zero_add, weightIncrement,
              pow_zero, pow_one, div_one]
            rw [div_div, pow_two]
        | succ m ih =>
            rw [sum_range_succ, ih]
            simp [weightIncrement]
      exact le_of_eq (heq m)

theorem primeWeight_eq_convolution (B : ℝ) {n : ℕ} (hn : n ≠ 0) :
    primeWeight B n =
      (weightDivisorAF B * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply,
    moment_divisor_product (f := weightDivisorAF B) (momentProfileAF_isMultiplicative _) hn]
  unfold primeWeight
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  simp only [weightDivisorAF, momentProfileAF_prime_pow (weightIncrement B)
    (fun _ => rfl) hpp]
  rw [hm]
  exact (sum_weightIncrement B p m).symm

theorem weight_reciprocal_prefix_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, weightDivisorAF B d / (d : ℝ)) ≤ exp B := by
  let f := momentReciprocalAF (weightDivisorAF B)
  have hf : ∀ n, 0 ≤ f n := momentReciprocalAF_nonneg (weightDivisorAF_nonneg hB)
  have hmult : f.IsMultiplicative :=
    momentReciprocalAF_isMultiplicative (momentProfileAF_isMultiplicative _)
  have hsub : Ioc 0 N ⊆ N.factorial.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2, Nat.factorial_ne_zero N⟩
  have hstart : (∑ d ∈ Ioc 0 N, weightDivisorAF B d / (d : ℝ)) ≤
      ∑ d ∈ N.factorial.divisors, f d :=
    sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hf d)
  rw [moment_divisor_product hmult (Nat.factorial_ne_zero N)] at hstart
  have hprod : (∏ p ∈ N.factorial.primeFactors,
      ∑ v ∈ range (N.factorial.factorization p + 1), f (p ^ v)) ≤
      ∏ p ∈ N.factorial.primeFactors, exp (B / (p : ℝ) ^ 2) := by
    apply prod_le_prod₀
    · intro p hp
      exact sum_nonneg (fun v hv => hf _)
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [f, momentReciprocalAF_apply, weightDivisorAF,
        momentProfileAF_prime_pow (weightIncrement B) (fun _ => rfl) hpp, Nat.cast_pow]
      exact (weightIncrement_reciprocal_sum hB p _).trans (by
        simpa only [add_comm] using (Real.add_one_le_exp (B / (p : ℝ) ^ 2)))
  have hsq := moment_sum_inv_squares_le_one N.factorial.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors, exp (B / (p : ℝ) ^ 2) :=
      hstart.trans hprod
    _ = exp (B * ∑ p ∈ N.factorial.primeFactors, 1 / (p : ℝ) ^ 2) := by
      rw [← exp_sum, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ exp B := by
      apply exp_le_exp.mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hB

theorem euler_weight_mean : eulerWeightMean := by
  intro B hB N
  have hi : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hi]
  have hprofile : (∑ n ∈ Ioc 0 N, primeWeight B n) =
      ∑ n ∈ Ioc 0 N,
        (weightDivisorAF B * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    apply sum_congr rfl
    intro n hn
    exact primeWeight_eq_convolution B (ne_of_gt (mem_Ioc.mp hn).1)
  rw [hprofile, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, weightDivisorAF B d * ((N : ℝ) / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (weightDivisorAF_nonneg hB d)
    _ = (N : ℝ) * (∑ d ∈ Ioc 0 N, weightDivisorAF B d / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ (N : ℝ) * exp B :=
      mul_le_mul_of_nonneg_left (weight_reciprocal_prefix_le hB N) (Nat.cast_nonneg N)
    _ = exp B * (N : ℝ) := by ring

#check @LambertDigits.Pairs.EqualValues.euler_weight_mean
#print axioms euler_weight_mean

end LambertDigits.Pairs.EqualValues
