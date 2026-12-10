import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FiniteEulerBound
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Linear prefix bounds when the prime coefficient is at most one

Replacing the divisor convolution by zeta removes the logarithm from the
prefix bound. This is the exponential-moment profile needed for the actual
small-prime height. All multiplicative and Euler inputs are explicit.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

theorem profileAF_prime_pow_le_zeta_convolution (W : ℕ → ℝ)
    (hW0 : W 0 = 1) (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 1)
    {p : ℕ} (hp : p.Prime) (v : ℕ) :
    profileAF W (p ^ v) ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * repeatedAF W) (p ^ v) := by
  rw [profileAF_prime_pow W hW0 hp v, ArithmeticFunction.coe_zeta_mul_apply]
  by_cases hv0 : v = 0
  · simp [hv0, hW0, repeatedAF_one]
  by_cases hv1 : v = 1
  · subst v
    have hs := single_le_sum (fun d hd => repeatedAF_nonneg W hW d)
      (Nat.one_mem_divisors.mpr (pow_ne_zero 1 hp.ne_zero))
    rw [repeatedAF_one] at hs
    exact hW1.trans hs
  · have hs := single_le_sum (fun d hd => repeatedAF_nonneg W hW d)
      ((p ^ v).mem_divisors_self (pow_ne_zero v hp.ne_zero))
    simpa only [repeatedAF_prime_pow W hp, repeatedWeight, if_neg hv0, if_neg hv1] using hs

theorem profileAF_le_zeta_convolution (W : ℕ → ℝ)
    (hW0 : W 0 = 1) (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 1) (n : ℕ) :
    profileAF W n ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * repeatedAF W) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hm : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * repeatedAF W).IsMultiplicative :=
    hz.mul (profileAF_isMultiplicative (repeatedWeight W))
  rw [(profileAF_isMultiplicative W).multiplicative_factorization _ hn,
    hm.multiplicative_factorization _ hn]
  apply prod_le_prod₀
  · intro p hp
    exact profileAF_nonneg W hW _
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors
      (by simpa only [Nat.support_factorization] using hp)
    exact profileAF_prime_pow_le_zeta_convolution W hW0 hW hW1 hpp _

theorem profileAF_prefix_le_exp_no_log (W : ℕ → ℝ) (hW0 : W 0 = 1)
    (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 1)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2)
    (hbound : ∀ v, 2 ≤ v → W v ≤ C * r ^ v) (X : ℕ) :
    realPrefixSum (profileAF W) X ≤ (X : ℝ) * Real.exp (9 * C) := by
  have hmajor : realPrefixSum (profileAF W) X ≤
      ∑ n ∈ Ioc 0 X, (repeatedAF W * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    unfold realPrefixSum
    rw [mul_comm]
    exact sum_le_sum (fun n hn => profileAF_le_zeta_convolution W hW0 hW hW1 n)
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum] at hmajor
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, repeatedAF W d * ((X / d : ℕ) : ℝ) := hmajor
    _ ≤ ∑ d ∈ Ioc 0 X, repeatedAF W d * ((X : ℝ) / d) := by
      exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left Nat.cast_div_le
        (repeatedAF_nonneg W hW d))
    _ = (X : ℝ) * (∑ d ∈ Ioc 0 X, repeatedAF W d / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (repeated_reciprocal_prefix_le_exp W hW hC hr0 hr hbound X) (Nat.cast_nonneg X)

def exponentialRepeatedProfile (α : ℝ) (v : ℕ) : ℝ :=
  if v ≤ 1 then 1 else Real.exp (α * v)

theorem exponentialRepeatedProfile_nonneg (α : ℝ) (v : ℕ) :
    0 ≤ exponentialRepeatedProfile α v := by
  unfold exponentialRepeatedProfile
  split_ifs <;> positivity

theorem exponentialRepeatedProfile_eq_exp (α : ℝ) (v : ℕ) :
    exponentialRepeatedProfile α v = Real.exp (α * (if 2 ≤ v then (v : ℝ) else 0)) := by
  by_cases hv : 2 ≤ v
  · simp [exponentialRepeatedProfile, hv, show ¬v ≤ 1 by omega]
  · simp [exponentialRepeatedProfile, hv, show v ≤ 1 by omega]

theorem exponentialRepeatedProfile_prefix_le {α : ℝ} (hα : Real.exp α ≤ 3 / 2) (X : ℕ) :
    realPrefixSum (profileAF (exponentialRepeatedProfile α)) X ≤ (X : ℝ) * Real.exp 9 := by
  have hh := profileAF_prefix_le_exp_no_log (exponentialRepeatedProfile α)
    (by simp [exponentialRepeatedProfile]) (exponentialRepeatedProfile_nonneg α)
    (by simp [exponentialRepeatedProfile]) (C := 1) (by norm_num)
    (Real.exp_pos α).le hα (fun v hv => ?_) X
  · simpa only [mul_one] using hh
  · simp only [exponentialRepeatedProfile, show ¬v ≤ 1 by omega, if_false, one_mul]
    rw [mul_comm α (v : ℝ), Real.exp_nat_mul]

end
end LambertDigits.Digits.Foundation.Resonant
