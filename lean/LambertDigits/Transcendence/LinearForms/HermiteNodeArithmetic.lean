import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Numerical node-product estimate.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem factorial_ge_third_power (n : ℕ) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have he : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
    calc
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le n
  have hh : (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by
    exact (div_le_iff₀ hf).mp (hp.trans he)
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) _)).mpr
  nlinarith

theorem successor_power_le_three_mul (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ n ≤ 3 * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase : 1 + (n : ℝ)⁻¹ ≤ Real.exp ((n : ℝ)⁻¹) := by
    simpa only [add_comm] using Real.add_one_le_exp ((n : ℝ)⁻¹)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (n : ℝ)⁻¹) hbase n
  have hpow : (1 + (n : ℝ)⁻¹) ^ n ≤ 3 := by
    rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn0.ne'] at hp
    exact hp.trans Real.exp_one_lt_three.le
  have heq : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by
    field_simp
  rw [heq, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hpow (pow_nonneg hn0.le n)]

theorem successor_le_three_halves_power (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      push_cast
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

theorem hermite_sixth_power_le_quarter_power (n : ℕ) (hn : 4 ≤ n) :
    (((n : ℝ) + 1) / 6) ^ (n + 1) ≤ (1 / 2 : ℝ) * ((n : ℝ) / 4) ^ n := by
  have h1 := successor_power_le_three_mul n (by omega)
  have h2 := successor_le_three_halves_power n hn
  have hm : ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ≤
      (3 * (n : ℝ) ^ n) * (3 / 2 : ℝ) ^ n :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h6 : (6 : ℝ) ^ n = (3 / 2 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (((n : ℝ) + 1) ^ n * ((n : ℝ) + 1)) / ((6 : ℝ) ^ n * 6) := by
      rw [div_pow, pow_succ, pow_succ]
    _ ≤ ((3 * (n : ℝ) ^ n) * (3 / 2 : ℝ) ^ n) / ((6 : ℝ) ^ n * 6) :=
      div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by
      rw [h6, div_pow]
      field_simp
      have hfour : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        _ = (n : ℝ) ^ n * (((1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n) * 6) := by rw [hfour]; ring
        _ = _ := by ring

theorem factorial_pair_ge_quarter_power (n j : ℕ) (hj : j ≤ n) :
    (1 / 2 : ℝ) * ((n : ℝ) / 4) ^ n ≤
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n * (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
  have hchoose : ((n.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n j
  have hid : ((n.choose j : ℕ) : ℝ) * (j.factorial : ℝ) *
      ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hfac : (n.factorial : ℝ) ≤ (2 : ℝ) ^ n * (j.factorial : ℝ) *
      ((n - j).factorial : ℝ) := by
    rw [← hid]
    gcongr
  have heq : (n : ℝ) / 4 = (3 / 4 : ℝ) * ((n : ℝ) / 3) := by ring
  have h32 : (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n * ((n : ℝ) / 3) ^ n := by
      rw [heq, mul_pow]
      ring
    _ ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n * (n.factorial : ℝ) := by
      gcongr
      exact factorial_ge_third_power n
    _ ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n *
        ((2 : ℝ) ^ n * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
      gcongr
    _ = _ := by rw [h32]; ring

/-- The exact factorial lower bound carries the uniform constant six. -/
theorem hermite_factorial_product_lower_bound (k j : ℕ) (hk : 1 ≤ k) (hj : j < k) :
    ((k : ℝ) / 6) ^ k ≤
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) *
        (j.factorial : ℝ) * ((k - 1 - j).factorial : ℝ) := by
  by_cases hsmall : k ≤ 4
  · have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      interval_cases j <;> norm_num
  · have hn : 4 ≤ k - 1 := by omega
    have hs : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hpow := hermite_sixth_power_le_quarter_power (k - 1) hn
    have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast hs
    rw [hkcast, hs] at hpow
    exact hpow.trans (factorial_pair_ge_quarter_power (k - 1) j (by omega))

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.factorial_ge_third_power
#print axioms LambertDigits.Transcendence.LinearForms.successor_power_le_three_mul
#print axioms LambertDigits.Transcendence.LinearForms.successor_le_three_halves_power
#print axioms LambertDigits.Transcendence.LinearForms.hermite_sixth_power_le_quarter_power
#print axioms LambertDigits.Transcendence.LinearForms.factorial_pair_ge_quarter_power
#print axioms LambertDigits.Transcendence.LinearForms.hermite_factorial_product_lower_bound
