import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries

/-!
# Uniform elementary logarithmic remainders for local ideal factors

The estimates hold simultaneously for all positive inertia degrees.
No analytic or number-theoretic hypotheses are hidden.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Applications.Classical

theorem negLog_one_sub_le_two_mul {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x := by
  have hlt : x < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le
    (x := x) (by rwa [abs_of_nonneg hx]) 0
  simp only [sum_range_zero, zero_add, pow_one, abs_of_nonneg hx] at h
  have hlog : Real.log (1 - x) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  rw [abs_of_nonpos hlog] at h
  refine ⟨neg_nonneg.mpr hlog, h.trans ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith

theorem negLog_one_sub_sub_self_le {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |-Real.log (1 - x) - x| ≤ 2 * x ^ 2 := by
  have hlt : x < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le
    (x := x) (by rwa [abs_of_nonneg hx]) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one,
    Nat.cast_one, div_one, abs_of_nonneg hx] at h
  norm_num only at h
  have heq : |-Real.log (1 - x) - x| = |x + Real.log (1 - x)| := by
    rw [show -Real.log (1 - x) - x = -(x + Real.log (1 - x)) by ring, abs_neg]
  rw [heq]
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxhalf)]

/-- All inertia degrees admit the same quadratic error. -/
theorem negLog_one_sub_pow_error {q : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1 / 2)
    {f : ℕ} (hf : 0 < f) :
    |-Real.log (1 - q ^ f) - (if f = 1 then q else 0)| ≤ 2 * q ^ 2 := by
  by_cases hf1 : f = 1
  · simpa only [hf1, pow_one, if_true] using negLog_one_sub_sub_self_le hq hqhalf
  · rw [if_neg hf1, sub_zero]
    have hqone : q ≤ 1 := by linarith
    have hpow : q ^ f ≤ q := pow_le_of_le_one hq hqone (Nat.ne_of_gt hf)
    have hpow2 : q ^ f ≤ q ^ 2 := pow_le_pow_of_le_one hq hqone (by omega)
    have hh := negLog_one_sub_le_two_mul (pow_nonneg hq f) (hpow.trans hqhalf)
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans (mul_le_mul_of_nonneg_left hpow2 (by norm_num))

theorem prime_rpow_neg_pos_le_half {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 < (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  refine ⟨Real.rpow_pos_of_pos hp0 _, ?_⟩
  calc
    (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2

theorem prime_rpow_neg_sq_le {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    ((p : ℝ) ^ (-s)) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hh : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hs)
  calc
    ((p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 := by
      gcongr
    _ = 1 / (p : ℝ) ^ 2 := by rw [inv_pow, one_div]

theorem summable_prime_inverse_sq :
    Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ) ^ 2) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).subtype _

#print axioms negLog_one_sub_pow_error
#print axioms prime_rpow_neg_sq_le

end LambertDigits.Applications.Classical
