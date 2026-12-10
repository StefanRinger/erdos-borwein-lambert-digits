import LambertDigits.Pairs.EqualValues.Weights
import Mathlib.Data.Nat.Totient

/-! # The prime-divisor factor in the local Gaussian bound

The finite Euler quotient is first defined directly as a prime product.
Its majorization by the already summed weight therefore needs no
additional totient interface.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Euler product for `n / φ(n)` on positive natural numbers. -/
def primeRatio (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

/-- Identification with the classical totient quotient, including `n=1`. -/
theorem primeRatio_eq_div_totient {n : ℕ} (hn : n ≠ 0) :
    primeRatio n = (n : ℝ) / (n.totient : ℝ) := by
  have hphi : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hprod : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply prod_pos
    intro p hp
    have hh : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hcast : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega : 1 ≤ p),
      Nat.cast_one]
  have hh := congrArg (fun a : ℕ => (a : ℝ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at hh
  rw [hcast] at hh
  unfold primeRatio
  rw [prod_div_distrib]
  exact (div_eq_div_iff hprod.ne' hphi.ne').mpr (by simpa only [mul_comm] using hh)

theorem ratio_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p / (p - 1) := by
  have hd : 0 < p - 1 := by linarith
  exact (le_div_iff₀ hd).mpr (by linarith)

theorem ratio_le_two {p : ℝ} (hp : 2 ≤ p) : p / (p - 1) ≤ 2 := by
  have hd : 0 < p - 1 := by linarith
  exact (div_le_iff₀ hd).mpr (by linarith)

/-- A uniform factor comparison for every natural-number exponent. -/
theorem ratio_pow_le_weight {p : ℝ} (hp : 2 ≤ p) (t : ℕ) :
    (p / (p - 1)) ^ t ≤ 1 + (t : ℝ) * 2 ^ t / p := by
  let r : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hd : p - 1 ≠ 0 := by linarith
  have hr1 : 1 ≤ r := ratio_ge_one hp
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hr2 : r ≤ 2 := ratio_le_two hp
  have hid : p * (r - 1) = r := by
    dsimp [r]
    field_simp [hd]
    <;> ring
  have hbound : ∀ t : ℕ, p * (r ^ t - 1) ≤ (t : ℝ) * 2 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h2 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      have hright : 0 ≤ (t : ℝ) * 2 ^ t := mul_nonneg ht (by positivity)
      calc
        p * (r ^ (t + 1) - 1) = r * (p * (r ^ t - 1)) + r := by
          rw [pow_succ]
          nlinarith [hid]
        _ ≤ r * ((t : ℝ) * 2 ^ t) + r := by gcongr
        _ ≤ 2 * ((t : ℝ) * 2 ^ t) + 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hr2 hright) hr2
        _ ≤ ((t + 1 : ℕ) : ℝ) * 2 ^ (t + 1) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ]
          nlinarith
  have hh := hbound t
  have hdiv : r ^ t - 1 ≤ (t : ℝ) * 2 ^ t / p :=
    (le_div_iff₀ hp0).mpr (by simpa only [mul_comm] using hh)
  change r ^ t ≤ _
  linarith

theorem primeRatio_ge_one (n : ℕ) : 1 ≤ primeRatio n := by
  apply one_le_prod₀
  intro p hp
  exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)

/-- Reduces the arithmetic envelope of the Gaussian fiber to the established weight mean. -/
theorem primeRatio_pow_le_primeWeight (n t : ℕ) :
    primeRatio n ^ t ≤ primeWeight ((t : ℝ) * 2 ^ t) n := by
  unfold primeRatio primeWeight
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro p hp
    exact pow_nonneg (zero_le_one.trans
      (ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))) t
  · intro p hp
    exact ratio_pow_le_weight (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) t

/-- An explicit linear mean for every fixed power of the Euler quotient. -/
theorem sum_primeRatio_pow_le (t K : ℕ) :
    (∑ n ∈ Icc 1 K, primeRatio n ^ t) ≤
      Real.exp ((t : ℝ) * 2 ^ t) * (K : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 K, primeWeight ((t : ℝ) * 2 ^ t) n :=
      sum_le_sum (fun n _ => primeRatio_pow_le_primeWeight n t)
    _ ≤ _ := euler_weight_mean _ (by positivity) K

#check @LambertDigits.Pairs.EqualValues.primeRatio_eq_div_totient
#check @LambertDigits.Pairs.EqualValues.primeRatio_pow_le_primeWeight
#check @LambertDigits.Pairs.EqualValues.sum_primeRatio_pow_le
#print axioms primeRatio_eq_div_totient
#print axioms primeRatio_pow_le_primeWeight
#print axioms sum_primeRatio_pow_le

end LambertDigits.Pairs.EqualValues
