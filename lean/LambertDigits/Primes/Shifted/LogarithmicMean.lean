import LambertDigits.Rates.FactorWeight

/-! # Logarithmic means of divisor-monotone weights

The lower-parameter input for `lem:ew` applies to the actual
truncated prime-factor count. It requires only positivity and divisor
monotonicity, so no replacement by the full prime-factor count is made.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: a logarithmic mean for every nonnegative weight
that decreases when an additional divisor is multiplied in.
-/
theorem divisor_monotone_logarithmic_sum_le (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hdiv : ∀ d n, n ≠ 0 → d ∣ n → f n ≤ f d) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * Real.log n) ≤
      Real.log 4 * N * (∑ n ∈ Icc 1 N, f n / n) := by
  have hpoint : ∀ n ∈ Icc 1 N,
      f n * Real.log n ≤
        ∑ d ∈ n.divisors, f d * vonMangoldt (n / d) := by
    intro n hn
    calc
      f n * Real.log n =
          ∑ d ∈ n.divisors, f n * vonMangoldt (n / d) := by
        rw [← mul_sum, Nat.sum_div_divisors, vonMangoldt_sum]
      _ ≤ _ := sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (hdiv d n (Nat.ne_of_gt (mem_Icc.mp hn).1)
          (Nat.mem_divisors.mp hd).1) vonMangoldt_nonneg
  have hswap :
      (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * vonMangoldt (n / d)) =
        ∑ d ∈ Icc 1 N, f d * ∑ k ∈ Icc 1 (N / d), vonMangoldt k := by
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
          if d ∣ n then f d * vonMangoldt (n / d) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [LambertDigits.Rates.divisors_eq_filter_Icc hn, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [← sum_filter, ← mul_sum, LambertDigits.Rates.sum_Icc_dvd_quotient N d (mem_Icc.mp hd).1]
  refine (sum_le_sum hpoint).trans_eq hswap |>.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hpsi := LambertDigits.Rates.psi_nat_le_mul_log_four (N / d)
  rw [LambertDigits.Rates.psi_nat_eq_sum] at hpsi
  have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
    Nat.cast_div_le
  calc
    f d * (∑ k ∈ Icc 1 (N / d), vonMangoldt k) ≤
        f d * (((N / d : ℕ) : ℝ) * Real.log 4) :=
      mul_le_mul_of_nonneg_left hpsi (hf d)
    _ ≤ f d * (((N : ℝ) / d) * Real.log 4) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfloor
        (Real.log_nonneg (by norm_num))) (hf d)
    _ = _ := by ring

/-- `lem:ew`: removal of the logarithmic weight.
-/
theorem divisor_monotone_sum_le (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hdiv : ∀ d n, n ≠ 0 → d ∣ n → f n ≤ f d)
    {D : ℕ} (hD : 2 ≤ D) :
    (∑ n ∈ Icc 1 D, f n) ≤
      (Real.log 4 + (Real.exp 1)⁻¹) * D / Real.log D * (∑ n ∈ Icc 1 D, f n / n) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hl : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hsplit :
      (∑ n ∈ Icc 1 D, f n) * Real.log D ≤
        (Real.log 4 + (Real.exp 1)⁻¹) * D * (∑ n ∈ Icc 1 D, f n / n) := by
    have hrest : (∑ n ∈ Icc 1 D, f n * Real.log ((D : ℝ) / n)) ≤
        (Real.exp 1)⁻¹ * D * (∑ n ∈ Icc 1 D, f n / n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      convert mul_le_mul_of_nonneg_left (LambertDigits.Rates.log_le_div_exp_one (div_pos hD0 hn0))
        (hf n) using 1 <;> ring
    have hid : (∑ n ∈ Icc 1 D, f n) * Real.log D =
        (∑ n ∈ Icc 1 D, f n * Real.log n) +
          ∑ n ∈ Icc 1 D, f n * Real.log ((D : ℝ) / n) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      rw [Real.log_div hD0.ne' (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hn).1))]
      ring
    rw [hid]
    nlinarith [divisor_monotone_logarithmic_sum_le f hf hdiv D]
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  convert hsplit using 1 <;> ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.divisor_monotone_logarithmic_sum_le
#print axioms LambertDigits.Primes.Shifted.divisor_monotone_sum_le
