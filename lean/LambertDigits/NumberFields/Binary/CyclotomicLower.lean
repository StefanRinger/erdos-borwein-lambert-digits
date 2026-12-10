import LambertDigits.NumberFields.Binary.CyclotomicPrimeStructure
import LambertDigits.NumberFields.Binary.OddEulerProduct
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The binary cyclotomic lower bound

The checked completion's `5/12` estimate follows from finite Möbius
inversion and the finite odd Euler-product bound.
-/
noncomputable section
open Polynomial Finset ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius
namespace LambertDigits.NumberFields.Binary

/-- Möbius inversion of the evaluated cyclotomic product. -/
theorem twoCyclotomic_moebius {n : ℕ} (hn : 0 < n) :
    (twoCyclotomic n : ℝ) =
      ∏ x ∈ n.divisorsAntidiagonal, ((2 : ℝ) ^ x.2 - 1) ^ μ x.1 := by
  have hf (m : ℕ) (_hm : 0 < m) : (cyclotomic m ℝ).eval 2 ≠ 0 :=
    (cyclotomic_pos' m (by norm_num : (1 : ℝ) < 2)).ne'
  have hg (m : ℕ) (hm : 0 < m) : (2 : ℝ) ^ m - 1 ≠ 0 := by
    have h := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hm.ne'
    linarith
  have hprod (m : ℕ) (hm : 0 < m) :
      (∏ i ∈ m.divisors, (cyclotomic i ℝ).eval 2) = (2 : ℝ) ^ m - 1 := by
    have h := congrArg (fun f : ℝ[X] => f.eval 2) (prod_cyclotomic_eq_X_pow_sub_one hm ℝ)
    simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using h
  rw [twoCyclotomic_realCast]
  exact ((prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg).mp hprod n hn).symm

/-- The totient is the corresponding finite Möbius-weighted degree sum. -/
theorem totient_moebius_degree {n : ℕ} (hn : 0 < n) :
    (∑ x ∈ n.divisorsAntidiagonal, (x.2 : ℤ) * μ x.1) = n.totient := by
  have hsum (m : ℕ) (_hm : 0 < m) :
      (∑ i ∈ m.divisors, (i.totient : ℤ)) = m := by exact_mod_cast Nat.sum_totient m
  have h := (sum_eq_iff_sum_mul_moebius_eq.mp hsum) n hn
  simpa only [Int.cast_id, mul_comm] using h

private theorem prod_two_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (2 : ℝ) ^ f i) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (by norm_num)]

/-- The exact normalized finite cyclotomic product. -/
theorem twoCyclotomic_normalized_product {n : ℕ} (hn : 0 < n) :
    (twoCyclotomic n : ℝ) = (2 : ℝ) ^ n.totient *
      ∏ x ∈ n.divisorsAntidiagonal, (1 - (1 / 2 : ℝ) ^ x.2) ^ μ x.1 := by
  have he (d : ℕ) : (2 : ℝ) ^ d - 1 = 2 ^ d * (1 - (1 / 2 : ℝ) ^ d) := by
    have hmul : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  rw [twoCyclotomic_moebius hn]
  simp_rw [he, mul_zpow]
  rw [prod_mul_distrib]
  congr 1
  have hz (x : ℕ × ℕ) : ((2 : ℝ) ^ x.2) ^ μ x.1 = (2 : ℝ) ^ ((x.2 : ℤ) * μ x.1) := by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hz]
  rw [prod_two_zpow, totient_moebius_degree hn, zpow_natCast]

/-- The checked lower bound for every positive odd index. -/
theorem twoCyclotomic_lower_of_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    (5 : ℝ) / 12 * 2 ^ n.totient ≤ twoCyclotomic n := by
  have hfactor (x : ℕ × ℕ) (hx : x ∈ n.divisorsAntidiagonal) :
      1 - (1 / 2 : ℝ) ^ x.2 ≤ (1 - (1 / 2 : ℝ) ^ x.2) ^ μ x.1 := by
    have hd := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hpow : (1 / 2 : ℝ) ^ x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'
    have hnon : 0 ≤ (1 / 2 : ℝ) ^ x.2 := by positivity
    have hq : 0 < 1 - (1 / 2 : ℝ) ^ x.2 := by linarith
    rcases moebius_eq_or x.1 with h | h | h
    · rw [h, zpow_zero]; linarith
    · rw [h, zpow_one]
    · rw [h, zpow_neg_one]
      rw [← one_div]
      apply (le_div_iff₀ hq).mpr
      nlinarith
  have hp := Finset.prod_le_prod₀ (s := n.divisorsAntidiagonal) (fun x hx =>
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) hfactor
  have hl := odd_binary_product_lower n.divisors
    (fun d hd => hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    (fun d hd => Nat.pos_of_mem_divisors hd)
  rw [Nat.prod_divisorsAntidiagonal' (fun _ d => 1 - (1 / 2 : ℝ) ^ d)] at hp
  rw [twoCyclotomic_normalized_product hn, mul_comm ((5 : ℝ) / 12)]
  exact mul_le_mul_of_nonneg_left (hl.trans hp) (by positivity)

end LambertDigits.NumberFields.Binary
#print axioms LambertDigits.NumberFields.Binary.twoCyclotomic_lower_of_odd
