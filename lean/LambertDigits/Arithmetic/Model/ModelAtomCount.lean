import LambertDigits.Arithmetic.Model.Foundations
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Elementary counting of small core atoms

Paper: `sieve:divisorcount`. The printed argument counts ordered positive
factorizations. Here they are represented by Dirichlet powers of ζ.
The existing Mathlib prefix convolution identity counts the last
factor at each step; neither a fundamental sieve contract nor a
prime model is imported.

-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelAtomCount

set_option backward.isDefEq.respectTransparency false

/-- Dirichlet powers of ζ count ordered positive factorizations. -/
def orderedFactors (r : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ r

theorem ordered_factors_succ (r n : ℕ) :
    orderedFactors (r + 1) n = ∑ d ∈ n.divisors, orderedFactors r d := by
  unfold orderedFactors
  rw [pow_succ, ArithmeticFunction.coe_mul_zeta_apply]

theorem ordered_factors_nonneg (r n : ℕ) : 0 ≤ orderedFactors r n := by
  induction r generalizing n with
  | zero =>
      simp only [orderedFactors, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | succ r ih =>
      rw [ordered_factors_succ]
      exact sum_nonneg (fun d _ => ih d)

theorem ordered_factors_multiplicative (r : ℕ) :
    (orderedFactors r).IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.natCast).pow

theorem ordered_factors_one (r : ℕ) : orderedFactors r 1 = 1 :=
  (ordered_factors_multiplicative r).1

/-- The r distinct positions of the sole factor n already give r
factorizations when n>1. -/
theorem dimension_le_ordered_factors (r n : ℕ) (hn : 1 < n) :
    (r : ℝ) ≤ orderedFactors r n := by
  induction r with
  | zero => simpa using ordered_factors_nonneg 0 n
  | succ r ih =>
      have hn0 : n ≠ 0 := by omega
      have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
        intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact Nat.one_mem_divisors.mpr hn0
        · have hd' : d = n := mem_singleton.mp hd
          subst d
          exact Nat.mem_divisors_self n hn0
      have hs : orderedFactors r 1 + orderedFactors r n ≤
          ∑ d ∈ n.divisors, orderedFactors r d := by
        calc
          _ = ∑ d ∈ ({1, n} : Finset ℕ), orderedFactors r d := by
            rw [sum_pair (by omega : (1 : ℕ) ≠ n)]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ => ordered_factors_nonneg r d)
      rw [ordered_factors_one] at hs
      rw [ordered_factors_succ]
      push_cast
      linarith

/-- Assigning each complete prime power to one position injects r^ω(n)
choices into the ordered factorizations; multiplicativity implements the
prime-power assignment exactly. -/
theorem omega_pow_le_ordered_factors (r n : ℕ) (hn : n ≠ 0) :
    (r : ℝ) ^ omega n ≤ orderedFactors r n := by
  have hcard : omega n = n.primeFactors.card := by
    simp only [omega, ArithmeticFunction.cardDistinctFactors_apply,
      Nat.primeFactors, List.card_toFinset]
  calc
    _ = ∏ _p ∈ n.primeFactors, (r : ℝ) := by rw [prod_const, hcard]
    _ ≤ ∏ p ∈ n.primeFactors, orderedFactors r (p ^ n.factorization p) := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg r)
      intro p hp
      have he : n.factorization p ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      exact dimension_le_ordered_factors r _
        (Nat.one_lt_pow he (Nat.prime_of_mem_primeFactors hp).one_lt)
    _ = _ := by
      symm
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (ordered_factors_multiplicative r).multiplicative_factorization
          (orderedFactors r) hn

def harmonicSum (N : ℕ) : ℝ := ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹

theorem harmonic_sum_nonneg (N : ℕ) : 0 ≤ harmonicSum N :=
  sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem harmonic_sum_mono {M N : ℕ} (hMN : M ≤ N) :
    harmonicSum M ≤ harmonicSum N := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1, (mem_Ioc.mp ha).2.trans hMN⟩
  · intro a _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg a)

theorem harmonic_sum_le_log (N : ℕ) :
    harmonicSum N ≤ 1 + Real.log N := by
  have hi : Ioc 0 N = Icc 1 N := by
    ext a
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold harmonicSum
  rw [hi]
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log N

/-- Counting one factor last gives the paper's harmonic power, uniformly
in the number of positions and the natural cutoff. -/
theorem sum_ordered_factors_le (r N : ℕ) :
    (∑ n ∈ Ioc 0 N, orderedFactors (r + 1) n) ≤
      (N : ℝ) * harmonicSum N ^ r := by
  induction r generalizing N with
  | zero =>
      have hs : (∑ n ∈ Ioc 0 N, orderedFactors 1 n) = (N : ℝ) := by
        simp only [orderedFactors, pow_one, ArithmeticFunction.natCoe_apply]
        exact_mod_cast ArithmeticFunction.sum_Ioc_zeta N
      simp only [zero_add, pow_zero, mul_one]
      exact hs.le
  | succ r ih =>
      change (∑ n ∈ Ioc 0 N,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (r + 1 + 1)) n) ≤ _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      calc
        _ ≤ ∑ a ∈ Ioc 0 N, ((N : ℝ) / a) * harmonicSum N ^ r := by
          apply sum_le_sum
          intro a ha
          rw [ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply_ne (ne_of_gt (mem_Ioc.mp ha).1), Nat.cast_one, one_mul]
          have hp := pow_le_pow_left₀ (harmonic_sum_nonneg (N / a))
            (harmonic_sum_mono (Nat.div_le_self N a)) r
          exact (ih (N / a)).trans (mul_le_mul Nat.cast_div_le hp
            (pow_nonneg (harmonic_sum_nonneg _) _) (by positivity))
        _ = (N : ℝ) * harmonicSum N ^ (r + 1) := by
          rw [← sum_mul, pow_succ]
          have hs : (∑ a ∈ Ioc 0 N, (N : ℝ) / a) = (N : ℝ) * harmonicSum N := by
            rw [harmonicSum, mul_sum]
            apply sum_congr rfl
            intro a _
            simp only [div_eq_mul_inv]
          rw [hs]
          ring

/-- Equation `sieve:divisorcount`, on the literal positive natural prefix. -/
theorem omega_power_prefix_le (r N : ℕ) (hr : 1 ≤ r) :
    (∑ n ∈ Ioc 0 N, (r : ℝ) ^ omega n) ≤
      (N : ℝ) * (1 + Real.log N) ^ (r - 1) := by
  have hs := sum_ordered_factors_le (r - 1) N
  rw [Nat.sub_add_cancel hr] at hs
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, orderedFactors r n :=
      sum_le_sum (fun n hn => omega_pow_le_ordered_factors r n
        (ne_of_gt (mem_Ioc.mp hn).1))
    _ ≤ (N : ℝ) * harmonicSum N ^ (r - 1) := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (harmonic_sum_nonneg N) (harmonic_sum_le_log N) _)
      (Nat.cast_nonneg N)

/-- The same divisor-count estimate at a real cutoff, with the positive
integer sources represented by the natural floor. -/
theorem omega_power_sum_real_le (r : ℕ) (x : ℝ) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (r : ℝ) ^ omega n) ≤
      x * (1 + Real.log x) ^ (r - 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hf0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hf
  have hf1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hf
  have hlog := Real.log_le_log hf0 (Nat.floor_le hx0)
  have hi : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hi]
  apply (omega_power_prefix_le r ⌊x⌋₊ hr).trans
  have hb : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    linarith [Real.log_nonneg hf1]
  exact mul_le_mul (Nat.floor_le hx0)
    (pow_le_pow_left₀ hb (by linarith) _) (pow_nonneg hb _) hx0

/-- With no colors, only the unit core contributes: 0^ω(1)=1. -/
theorem omega_power_zero_prefix (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (0 : ℝ) ^ omega n) = 1 := by
  calc
    _ = ∑ n ∈ Icc 1 N, if n = 1 then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      by_cases h : n = 1
      · subst n
        simp [omega]
      · have hn1 : 1 < n := by have := (mem_Icc.mp hn).1; omega
        have hw : omega n ≠ 0 :=
          ne_of_gt (ArithmeticFunction.cardDistinctFactors_pos.mpr hn1)
        simp [h, zero_pow hw]
    _ = 1 := by simp [hN]

/-- The exact small-core sum with the
explicit common threshold N≥exp(2). Every natural dimension is included. -/
theorem small_core_sum_le (r : ℕ) (N : ℝ) (hN : Real.exp 2 ≤ N) :
    (∑ d ∈ Icc 1 ⌊N ^ (1 / 2 : ℝ)⌋₊, (r : ℝ) ^ omega d) ≤
      N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ r := by
  have hN0 : 0 < N := (Real.exp_pos 2).trans_le hN
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).trans hN
  have hlog : 2 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hN
  have hx1 : 1 ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  by_cases hr0 : r = 0
  · subst r
    have hf : 1 ≤ ⌊N ^ (1 / 2 : ℝ)⌋₊ := Nat.floor_pos.mpr hx1
    simpa only [Nat.cast_zero, pow_zero, mul_one] using
      (omega_power_zero_prefix _ hf).trans_le hx1
  · have hr : 1 ≤ r := by omega
    apply (omega_power_sum_real_le r _ hr hx1).trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN0.le _)
    have hbase : 1 + Real.log (N ^ (1 / 2 : ℝ)) ≤ 2 * Real.log N := by
      rw [Real.log_rpow hN0]
      linarith
    exact (pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1]) hbase (r - 1)).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * Real.log N) (Nat.sub_le r 1))

#print axioms omega_pow_le_ordered_factors
#print axioms sum_ordered_factors_le
#print axioms omega_power_prefix_le
#print axioms omega_power_sum_real_le
#print axioms small_core_sum_le

end LambertDigits.Arithmetic.Model.ModelAtomCount
