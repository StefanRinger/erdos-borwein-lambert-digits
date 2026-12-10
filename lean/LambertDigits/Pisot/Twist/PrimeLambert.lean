import LambertDigits.Pisot.Twist.BasicData
import LambertDigits.Pisot.Twist.LambertBasis
import LambertDigits.NumberFields.Quadratic.ChiFourSeries

/-! # Literal prime-index Lambert identities

The arithmetic prime restriction is used only in the coefficient
identifications. Convergence of the filtered kernels holds for every set.
The coefficient identity for the prime-two correction is stated at positive
indices: its periodic extension deliberately has a nonzero value at zero.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem indicator_abs_le_one (A : Set ℕ) (n : ℕ) :
    |((if n ∈ A then 1 else 0 : ℤ) : ℝ)| ≤ 1 := by
  by_cases hn : n ∈ A <;> simp [hn]

private theorem chiOdd_abs_le_one (n : ℕ) : |(chiOdd (n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hn : Odd (n : ℤ) <;> simp [chiOdd, hn]

private theorem chiAlt_abs_le_one (n : ℕ) : |(chiAlt (n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hn : Odd (n : ℤ) <;> simp [chiAlt, hn]

private theorem chiFour_nat (n : ℕ) : chiFour (n : ℤ) = LambertDigits.NumberFields.Quadratic.chi4AF n := by
  simp [chiFour, LambertDigits.NumberFields.Quadratic.chi4AF_apply]

private theorem chiFour_abs_le_one (n : ℕ) : |(chiFour (n : ℤ) : ℝ)| ≤ 1 := by
  rw [chiFour_nat]
  exact LambertDigits.NumberFields.Quadratic.chi4AF_abs_le_one n

theorem hasSum_chiOdd_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ+ => (chiOdd (n : ℤ) : ℝ) * s ^ (n : ℕ))
      (s / (1 - s ^ 2)) := by
  simpa only [chiOdd, Int.odd_coe_nat] using hasSum_oddIndicator_mul_pow hs0 hs1

theorem hasSum_chiAlt_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ+ => (chiAlt (n : ℤ) : ℝ) * s ^ (n : ℕ))
      (s / (1 + s)) := by
  simpa only [chiAlt, Int.odd_coe_nat] using hasSum_alternating_mul_pow hs0 hs1

theorem chiOdd_lambert_row {β : ℝ} (hβ : 1 < β) (a : ℕ+) :
    (∑' j : ℕ+, (chiOdd (j : ℤ) : ℝ) *
      (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) =
        1 / (β ^ (a : ℕ) - (β ^ (a : ℕ))⁻¹) := by
  have hx : 1 < β ^ (a : ℕ) := one_lt_pow₀ hβ a.pos.ne'
  have hβ0 : 0 < β := by linarith
  calc
    _ = ∑' j : ℕ+, (chiOdd (j : ℤ) : ℝ) *
        ((β ^ (a : ℕ))⁻¹) ^ (j : ℕ) := by
      apply tsum_congr
      intro j
      simp only [inv_pow, pow_mul]
    _ = (β ^ (a : ℕ))⁻¹ / (1 - ((β ^ (a : ℕ))⁻¹) ^ 2) :=
      (hasSum_chiOdd_mul_pow (inv_pos.mpr (pow_pos hβ0 _))
        (inv_lt_one_of_one_lt₀ hx)).tsum_eq
    _ = _ := inv_div_one_sub_inv_sq hx

theorem chiFour_lambert_row {β : ℝ} (hβ : 1 < β) (a : ℕ+) :
    (∑' j : ℕ+, (chiFour (j : ℤ) : ℝ) *
      (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) =
        1 / (β ^ (a : ℕ) + (β ^ (a : ℕ))⁻¹) := by
  simpa only [chiFour_nat] using LambertDigits.NumberFields.Quadratic.chi4_lambert_row hβ a

theorem chiAlt_lambert_row {β : ℝ} (hβ : 1 < β) (a : ℕ+) :
    (∑' j : ℕ+, (chiAlt (j : ℤ) : ℝ) *
      (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) = 1 / (β ^ (a : ℕ) + 1) := by
  have hx : 1 < β ^ (a : ℕ) := one_lt_pow₀ hβ a.pos.ne'
  have hβ0 : 0 < β := by linarith
  calc
    _ = ∑' j : ℕ+, (chiAlt (j : ℤ) : ℝ) *
        ((β ^ (a : ℕ))⁻¹) ^ (j : ℕ) := by
      apply tsum_congr
      intro j
      simp only [inv_pow, pow_mul]
    _ = (β ^ (a : ℕ))⁻¹ / (1 + (β ^ (a : ℕ))⁻¹) :=
      (hasSum_chiAlt_mul_pow (inv_pos.mpr (pow_pos hβ0 _))
        (inv_lt_one_of_one_lt₀ hx)).tsum_eq
    _ = _ := inv_div_one_add_inv (pow_pos hβ0 _)

private theorem odd_of_mem_oddPrimes {A : Set ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) {p : ℕ} (hp : p ∈ oddPrimes A) : Odd p := by
  have hpa : p ∈ A := hp.1
  have hp2 : p ≠ 2 := by simpa only [Set.mem_singleton_iff] using hp.2
  exact (hA p hpa).odd_of_ne_two hp2

private theorem odd_div_iff {p n : ℕ} (hp : Odd p) (hpn : p ∣ n) :
    Odd (n / p) ↔ Odd n := by
  have hh := Nat.odd_mul (m := p) (n := n / p)
  rw [Nat.mul_div_cancel' hpn] at hh
  simpa only [hp, true_and] using hh.symm

theorem lambertConvolution_oddPrimes_odd (A : Set ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (n : ℕ) :
    lambertConvolution (fun p => if p ∈ oddPrimes A then 1 else 0)
      (fun j => chiOdd (j : ℤ)) n = chiOdd (n : ℤ) * primeOddCount A n := by
  unfold lambertConvolution primeOddCount LambertDigits.Averages.stronglyAdditiveCompanion
  rw [Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hpA : p ∈ oddPrimes A
  · have hprime := hA p hpA.1
    have heq := odd_div_iff (odd_of_mem_oddPrimes hA hpA) (Nat.dvd_of_mem_divisors hp)
    simp only [if_pos hpA, if_pos hprime, one_mul, mul_one]
    simp only [chiOdd, Int.odd_coe_nat, heq]
  · simp [hpA]

private theorem chi4AF_sq_of_odd {p : ℕ} (hp : Odd p) :
    LambertDigits.NumberFields.Quadratic.chi4AF p ^ 2 = 1 := by
  rw [LambertDigits.NumberFields.Quadratic.chi4AF_apply, ZMod.χ₄_nat_eq_if_mod_four]
  have hp2 : p % 2 ≠ 0 := by have := Nat.odd_iff.mp hp; omega
  rw [if_neg hp2]
  split_ifs <;> norm_num

private theorem chiFour_div_of_odd {p n : ℕ} (hp : Odd p) (hpn : p ∣ n) :
    chiFour ((n / p : ℕ) : ℤ) = chiFour (n : ℤ) * LambertDigits.NumberFields.Quadratic.chi4AF p := by
  simp only [chiFour_nat]
  have hmul : LambertDigits.NumberFields.Quadratic.chi4AF p * LambertDigits.NumberFields.Quadratic.chi4AF (n / p) =
      LambertDigits.NumberFields.Quadratic.chi4AF n := by
    calc
      _ = LambertDigits.NumberFields.Quadratic.chi4AF (p * (n / p)) := by
        simp only [LambertDigits.NumberFields.Quadratic.chi4AF_apply, Nat.cast_mul, map_mul]
      _ = _ := by rw [Nat.mul_div_cancel' hpn]
  calc
    _ = (LambertDigits.NumberFields.Quadratic.chi4AF p ^ 2) * LambertDigits.NumberFields.Quadratic.chi4AF (n / p) := by
      rw [chi4AF_sq_of_odd hp, one_mul]
    _ = (LambertDigits.NumberFields.Quadratic.chi4AF p * LambertDigits.NumberFields.Quadratic.chi4AF (n / p)) *
        LambertDigits.NumberFields.Quadratic.chi4AF p := by ring
    _ = _ := by rw [hmul]

theorem lambertConvolution_oddPrimes_chiFour (A : Set ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (n : ℕ) :
    lambertConvolution (fun p => if p ∈ oddPrimes A then 1 else 0)
      (fun j => chiFour (j : ℤ)) n = chiFour (n : ℤ) * primeFourFunction A n := by
  unfold lambertConvolution primeFourFunction LambertDigits.Averages.stronglyAdditiveCompanion
  rw [Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hpA : p ∈ oddPrimes A
  · have hprime := hA p hpA.1
    simp only [if_pos hpA, if_pos hprime, one_mul]
    exact chiFour_div_of_odd (odd_of_mem_oddPrimes hA hpA) (Nat.dvd_of_mem_divisors hp)
  · simp [hpA]

theorem lambertConvolution_oddPrimes_alt (A : Set ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (n : ℕ) :
    lambertConvolution (fun p => if p ∈ oddPrimes A then 1 else 0)
      (fun j => chiAlt (j : ℤ)) n = chiAlt (n : ℤ) * primeOddCount A n := by
  unfold lambertConvolution primeOddCount LambertDigits.Averages.stronglyAdditiveCompanion
  rw [Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hpA : p ∈ oddPrimes A
  · have hprime := hA p hpA.1
    have heq := odd_div_iff (odd_of_mem_oddPrimes hA hpA) (Nat.dvd_of_mem_divisors hp)
    simp only [if_pos hpA, if_pos hprime, one_mul, mul_one]
    simp only [chiAlt, Int.odd_coe_nat, heq]
  · simp [hpA]

theorem lambertConvolution_indicator_remove_two (A : Set ℕ) (g : ℕ → ℤ) (n : ℕ) :
    lambertConvolution (fun p => if p ∈ A then 1 else 0) g n =
      lambertConvolution (fun p => if p ∈ oddPrimes A then 1 else 0) g n +
        if 2 ∈ A then (if 2 ∈ n.divisors then g (n / 2) else 0) else 0 := by
  have hterm (p : ℕ) :
      (if p ∈ A then 1 else 0 : ℤ) * g (n / p) =
        (if p ∈ oddPrimes A then 1 else 0 : ℤ) * g (n / p) +
          if p = 2 then (if 2 ∈ A then g (n / p) else 0) else 0 := by
    by_cases hp2 : p = 2
    · subst p
      by_cases h2 : 2 ∈ A <;> simp [oddPrimes, h2]
    · by_cases hpA : p ∈ A <;> simp [oddPrimes, hpA, hp2]
  unfold lambertConvolution
  simp_rw [hterm, sum_add_distrib]
  rw [sum_ite_eq']
  by_cases h2 : 2 ∈ A <;> simp [h2]

theorem primeTwoCorrection_eq_divisor (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    primeTwoCorrection A (n : ℤ) =
      if 2 ∈ A then (if 2 ∈ n.divisors then chiAlt ((n / 2 : ℕ) : ℤ) else 0) else 0 := by
  have hn0 : n ≠ 0 := by omega
  by_cases h2 : 2 ∈ A
  · simp only [primeTwoCorrection, if_pos h2, Nat.mem_divisors, hn0,
      not_false_eq_true, and_true, Nat.dvd_iff_mod_eq_zero, chiAlt,
      Int.odd_coe_nat, Nat.odd_iff]
    split_ifs <;> omega
  · simp [primeTwoCorrection, h2]

theorem lambertConvolution_primes_alt (A : Set ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) {n : ℕ} (hn : 1 ≤ n) :
    lambertConvolution (fun p => if p ∈ A then 1 else 0)
      (fun j => chiAlt (j : ℤ)) n =
      chiAlt (n : ℤ) * primeOddCount A n + primeTwoCorrection A (n : ℤ) := by
  rw [lambertConvolution_indicator_remove_two,
    lambertConvolution_oddPrimes_alt A hA, primeTwoCorrection_eq_divisor A hn]

theorem summable_primeMinusSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (β ^ (p : ℕ) - (β ^ (p : ℕ))⁻¹) else 0) := by
  apply (summable_weighted_lambert_rows hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiOdd (j : ℤ))
    (indicator_abs_le_one _) chiOdd_abs_le_one).congr
  intro p
  rw [chiOdd_lambert_row hβ]
  by_cases hp : (p : ℕ) ∈ oddPrimes A <;> simp [hp]

theorem summable_primePlusKernelSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (β ^ (p : ℕ) + (β ^ (p : ℕ))⁻¹) else 0) := by
  apply (summable_weighted_lambert_rows hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiFour (j : ℤ))
    (indicator_abs_le_one _) chiFour_abs_le_one).congr
  intro p
  rw [chiFour_lambert_row hβ]
  by_cases hp : (p : ℕ) ∈ oddPrimes A <;> simp [hp]

theorem summable_primePlusSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ A then
      (1 : ℝ) / (β ^ (p : ℕ) + 1) else 0) := by
  apply (summable_weighted_lambert_rows hβ
    (fun p => if p ∈ A then 1 else 0) (fun j => chiAlt (j : ℤ))
    (indicator_abs_le_one _) chiAlt_abs_le_one).congr
  intro p
  rw [chiAlt_lambert_row hβ]
  by_cases hp : (p : ℕ) ∈ A <;> simp [hp]

theorem primeMinusSeries_eq_betaSeries {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeMinusSeries β A =
      LambertDigits.Pisot.Geometry.betaSeries β (fun n => chiOdd (n : ℤ) * primeOddCount A n) := by
  have he := tsum_lambertConvolution_eq_rows hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiOdd (j : ℤ))
    (indicator_abs_le_one _) chiOdd_abs_le_one
  have hright : (∑' a : ℕ+, ((if (a : ℕ) ∈ oddPrimes A then 1 else 0 : ℤ) : ℝ) *
      ∑' j : ℕ+, (chiOdd (j : ℤ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) =
      primeMinusSeries β A := by
    apply tsum_congr
    intro a
    rw [chiOdd_lambert_row hβ]
    by_cases ha : (a : ℕ) ∈ oddPrimes A <;> simp [ha]
  rw [hright] at he
  rw [← he]
  apply tsum_congr
  intro n
  rw [lambertConvolution_oddPrimes_odd A hA]

theorem primePlusKernelSeries_eq_betaSeries {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primePlusKernelSeries β A =
      LambertDigits.Pisot.Geometry.betaSeries β (fun n => chiFour (n : ℤ) * primeFourFunction A n) := by
  have he := tsum_lambertConvolution_eq_rows hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiFour (j : ℤ))
    (indicator_abs_le_one _) chiFour_abs_le_one
  have hright : (∑' a : ℕ+, ((if (a : ℕ) ∈ oddPrimes A then 1 else 0 : ℤ) : ℝ) *
      ∑' j : ℕ+, (chiFour (j : ℤ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) =
      primePlusKernelSeries β A := by
    apply tsum_congr
    intro a
    rw [chiFour_lambert_row hβ]
    by_cases ha : (a : ℕ) ∈ oddPrimes A <;> simp [ha]
  rw [hright] at he
  rw [← he]
  apply tsum_congr
  intro n
  rw [lambertConvolution_oddPrimes_chiFour A hA]

theorem primePlusSeries_eq_betaSeries {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primePlusSeries β A = LambertDigits.Pisot.Geometry.betaSeries β
      (fun n => chiAlt (n : ℤ) * primeOddCount A n + primeTwoCorrection A (n : ℤ)) := by
  have he := tsum_lambertConvolution_eq_rows hβ
    (fun p => if p ∈ A then 1 else 0) (fun j => chiAlt (j : ℤ))
    (indicator_abs_le_one _) chiAlt_abs_le_one
  have hright : (∑' a : ℕ+, ((if (a : ℕ) ∈ A then 1 else 0 : ℤ) : ℝ) *
      ∑' j : ℕ+, (chiAlt (j : ℤ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) =
      primePlusSeries β A := by
    apply tsum_congr
    intro a
    rw [chiAlt_lambert_row hβ]
    by_cases ha : (a : ℕ) ∈ A <;> simp [ha]
  rw [hright] at he
  rw [← he]
  apply tsum_congr
  intro n
  rw [lambertConvolution_primes_alt A hA n.pos]

theorem primeMinusSeries_eq_geometricFraction {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    primeMinusSeries β A = ∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
      (β⁻¹) ^ (p : ℕ) / (1 - (β⁻¹) ^ (2 * (p : ℕ))) else 0 := by
  unfold primeMinusSeries
  apply tsum_congr
  intro p
  split_ifs
  · simpa only [inv_pow, ← pow_mul, Nat.mul_comm (p : ℕ) 2] using
      (inv_div_one_sub_inv_sq (one_lt_pow₀ hβ p.pos.ne')).symm
  · rfl

theorem primePlusKernelSeries_eq_geometricFraction {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    primePlusKernelSeries β A = ∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
      (β⁻¹) ^ (p : ℕ) / (1 + (β⁻¹) ^ (2 * (p : ℕ))) else 0 := by
  unfold primePlusKernelSeries
  apply tsum_congr
  intro p
  split_ifs
  · have hβ0 : 0 < β := by linarith
    simpa only [inv_pow, ← pow_mul, Nat.mul_comm (p : ℕ) 2] using
      (LambertDigits.NumberFields.Quadratic.inv_div_one_add_inv_sq (pow_pos hβ0 (p : ℕ))).symm
  · rfl

theorem summable_norm_primeMinusSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => ‖if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (β ^ (p : ℕ) - (β ^ (p : ℕ))⁻¹) else 0‖) :=
  (summable_primeMinusSeries hβ A).norm

theorem summable_norm_primePlusKernelSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => ‖if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (β ^ (p : ℕ) + (β ^ (p : ℕ))⁻¹) else 0‖) :=
  (summable_primePlusKernelSeries hβ A).norm

theorem summable_norm_primePlusSeries {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    Summable (fun p : ℕ+ => ‖if (p : ℕ) ∈ A then
      (1 : ℝ) / (β ^ (p : ℕ) + 1) else 0‖) :=
  (summable_primePlusSeries hβ A).norm

theorem summable_primeOdd_coefficients {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun n : ℕ+ =>
      ((chiOdd (n : ℤ) * primeOddCount A (n : ℕ) : ℤ) : ℝ) / β ^ (n : ℕ)) := by
  apply (summable_lambertConvolution_series hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiOdd (j : ℤ))
    (indicator_abs_le_one _) chiOdd_abs_le_one).congr
  intro n
  rw [lambertConvolution_oddPrimes_odd A hA]

theorem summable_primeFour_coefficients {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun n : ℕ+ =>
      ((chiFour (n : ℤ) * primeFourFunction A (n : ℕ) : ℤ) : ℝ) / β ^ (n : ℕ)) := by
  apply (summable_lambertConvolution_series hβ
    (fun p => if p ∈ oddPrimes A then 1 else 0) (fun j => chiFour (j : ℤ))
    (indicator_abs_le_one _) chiFour_abs_le_one).congr
  intro n
  rw [lambertConvolution_oddPrimes_chiFour A hA]

theorem summable_primeAlt_coefficients {β : ℝ} (hβ : 1 < β)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun n : ℕ+ =>
      ((chiAlt (n : ℤ) * primeOddCount A (n : ℕ) + primeTwoCorrection A (n : ℤ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) := by
  apply (summable_lambertConvolution_series hβ
    (fun p => if p ∈ A then 1 else 0) (fun j => chiAlt (j : ℤ))
    (indicator_abs_le_one _) chiAlt_abs_le_one).congr
  intro n
  rw [lambertConvolution_primes_alt A hA n.pos]

/-- Removing the single index two, on the actual positive index type. -/
theorem indicator_split_two (A : Set ℕ) (v : ℕ+ → ℝ) (p : ℕ+) :
    (if (p : ℕ) ∈ A then v p else 0) =
      (if (p : ℕ) ∈ oddPrimes A then v p else 0) +
        if p = 2 then (if 2 ∈ A then v 2 else 0) else 0 := by
  by_cases hp2 : p = 2
  · subst p
    by_cases h2 : 2 ∈ A <;> simp [oddPrimes, h2]
  · have hpv : (p : ℕ) ≠ 2 := by
      intro hh
      apply hp2
      apply Subtype.ext
      exact hh
    by_cases hpA : (p : ℕ) ∈ A <;> simp [oddPrimes, hpA, hp2, hpv]

private theorem summable_single_two (A : Set ℕ) (v : ℕ+ → ℝ) :
    Summable (fun p : ℕ+ => if p = 2 then (if 2 ∈ A then v 2 else 0) else 0) := by
  apply summable_of_ne_finset_zero (s := {2})
  intro p hp
  have hp2 : p ≠ 2 := by simpa using hp
  simp [hp2]

theorem summable_indicator_of_remove_two (A : Set ℕ) (v : ℕ+ → ℝ)
    (hs : Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then v p else 0)) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ A then v p else 0) := by
  apply (hs.add (summable_single_two A v)).congr
  intro p
  exact (indicator_split_two A v p).symm

theorem tsum_indicator_remove_two (A : Set ℕ) (v : ℕ+ → ℝ)
    (hs : Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then v p else 0)) :
    (∑' p : ℕ+, if (p : ℕ) ∈ A then v p else 0) =
      (∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then v p else 0) +
        if 2 ∈ A then v 2 else 0 := by
  calc
    _ = ∑' p : ℕ+, ((if (p : ℕ) ∈ oddPrimes A then v p else 0) +
        if p = 2 then (if 2 ∈ A then v 2 else 0) else 0) :=
      tsum_congr (indicator_split_two A v)
    _ = _ := by
      rw [hs.tsum_add (summable_single_two A v)]
      simp

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.primeMinusSeries_eq_betaSeries
#print axioms LambertDigits.Pisot.Twist.primePlusKernelSeries_eq_betaSeries
#print axioms LambertDigits.Pisot.Twist.primePlusSeries_eq_betaSeries
#print axioms LambertDigits.Pisot.Twist.summable_norm_primeMinusSeries
#print axioms LambertDigits.Pisot.Twist.summable_norm_primePlusKernelSeries
#print axioms LambertDigits.Pisot.Twist.summable_norm_primePlusSeries
#print axioms LambertDigits.Pisot.Twist.summable_primeOdd_coefficients
#print axioms LambertDigits.Pisot.Twist.summable_primeFour_coefficients
#print axioms LambertDigits.Pisot.Twist.summable_primeAlt_coefficients
#print axioms LambertDigits.Pisot.Twist.tsum_indicator_remove_two
