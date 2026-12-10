import LambertDigits.NumberFields.Quadratic.Definitions
import Mathlib.Data.Real.Basic

/-! # Euler factors of the actual character divisor sum -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

@[simp] theorem chi4AF_apply (n : ℕ) : chi4AF n = ZMod.χ₄ (n : ZMod 4) := rfl

theorem chi4AF_isMultiplicative : chi4AF.IsMultiplicative := by
  constructor
  · rfl
  · intro m n _
    simp only [chi4AF_apply, Nat.cast_mul, map_mul]

theorem h_isMultiplicative : h.IsMultiplicative :=
  chi4AF_isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast

theorem h_eq_sum_divisors (n : ℕ) : h n = ∑ d ∈ n.divisors, chi4AF d := by
  exact ArithmeticFunction.coe_mul_zeta_apply

theorem chi4AF_eq_zero_of_even {n : ℕ} (hn : Even n) : chi4AF n = 0 := by
  rw [chi4AF_apply, ZMod.χ₄_nat_eq_if_mod_four, if_pos (Nat.even_iff.mp hn)]

theorem h_eq_sum_odd_divisors (n : ℕ) :
    h n = ∑ d ∈ n.divisors with Odd d, ZMod.χ₄ (d : ZMod 4) := by
  rw [h_eq_sum_divisors, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : Odd d
  · simp [hd]
  · simp only [hd, if_false]
    exact chi4AF_eq_zero_of_even (Nat.not_odd_iff_even.mp hd)

theorem h_prime_pow_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    h (p ^ e) = ∑ j ∈ range (e + 1), (chi4AF p) ^ j := by
  rw [h_eq_sum_divisors, Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j _
  simp only [chi4AF_apply, Nat.cast_pow, map_pow]

theorem h_two_pow (e : ℕ) : h (2 ^ e) = 1 := by
  rw [h_prime_pow_sum Nat.prime_two]
  have htwo : chi4AF 2 = 0 := rfl
  simp [htwo]

theorem h_prime_pow_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (e : ℕ) :
    h (p ^ e) = (e : ℤ) + 1 := by
  rw [h_prime_pow_sum hp]
  have hpchi : chi4AF p = 1 := ZMod.χ₄_nat_one_mod_four hp4
  simp [hpchi]

theorem h_prime_pow_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (e : ℕ) :
    h (p ^ e) = if Even e then 1 else 0 := by
  rw [h_prime_pow_sum hp]
  have hpchi : chi4AF p = -1 := ZMod.χ₄_nat_three_mod_four hp4
  rw [hpchi, neg_one_geom_sum]
  simp only [Nat.even_add_one]
  split_ifs <;> rfl

theorem h_prime_pow_nonneg {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 ≤ h (p ^ e) := by
  rw [h_prime_pow_sum hp]
  have hc := ZMod.isQuadratic_χ₄ (p : ZMod 4)
  change chi4AF p = 0 ∨ chi4AF p = 1 ∨ chi4AF p = -1 at hc
  rcases hc with hc | hc | hc
  · apply sum_nonneg
    intro j _
    rw [hc]
    positivity
  · apply sum_nonneg
    intro j _
    rw [hc]
    positivity
  · rw [hc, neg_one_geom_sum]
    split_ifs <;> norm_num

theorem h_nonneg (n : ℕ) : 0 ≤ h n := by
  refine Nat.recOnPrimeCoprime (motive := fun n => 0 ≤ h n) (by simp) ?_ ?_ n
  · intro p e hp
    exact h_prime_pow_nonneg hp e
  · intro a b _ _ hab ha hb
    rw [h_isMultiplicative.map_mul_of_coprime hab]
    exact mul_nonneg ha hb

theorem h_prime_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) : h p = 0 := by
  simpa using h_prime_pow_three hp hp4 1

theorem h_zero_of_prime_three_dvd_not_sq {p n : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (hpn : p ∣ n) (hpn2 : ¬ p ^ 2 ∣ n) :
    h n = 0 := by
  obtain ⟨m, rfl⟩ := hpn
  have hpm : ¬ p ∣ m := by
    intro hpm
    obtain ⟨t, rfl⟩ := hpm
    apply hpn2
    exact ⟨t, by ring⟩
  rw [h_isMultiplicative.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpm),
    h_prime_three hp hp4, zero_mul]

theorem chi4AF_abs_le_one (n : ℕ) : |(chi4AF n : ℝ)| ≤ 1 := by
  have hc := ZMod.isQuadratic_χ₄ (n : ZMod 4)
  change chi4AF n = 0 ∨ chi4AF n = 1 ∨ chi4AF n = -1 at hc
  rcases hc with hc | hc | hc <;> simp [hc]

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.h_nonneg
#print axioms LambertDigits.NumberFields.Quadratic.h_zero_of_prime_three_dvd_not_sq
