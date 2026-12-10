import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! # The weighted finite Hölder stage of the Korobov reduction

The fiber energy is retained. This is a finite inequality, not an
assumed exponential-sum estimate.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Jensen after normalizing the total weight; the exponent is positive. -/
theorem weighted_sum_pow_le {I : Type*} (S : Finset I) (a b : I → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hA : 0 < ∑ i ∈ S, a i) (n : ℕ) :
    (∑ i ∈ S, a i * b i) ^ (n + 1) ≤
      (∑ i ∈ S, a i) ^ n * ∑ i ∈ S, a i * b i ^ (n + 1) := by
  let A := ∑ i ∈ S, a i
  have hA' : 0 < A := hA
  have hw : ∑ i ∈ S, a i / A = 1 := by
    rw [← sum_div]
    exact div_self hA'.ne'
  have hJ := Real.pow_arith_mean_le_arith_mean_pow S
    (fun i => a i / A) b (fun i hi => div_nonneg (ha i hi) hA'.le) hw hb (n + 1)
  simp_rw [div_mul_eq_mul_div] at hJ
  rw [← sum_div, ← sum_div, div_pow] at hJ
  have h := (div_le_div_iff₀ (pow_pos hA' _) hA').mp hJ
  apply (mul_le_mul_iff_right₀ hA').mp
  simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

/-- The second Hölder stage with the exact quadratic weight loss. -/
theorem norm_weighted_sum_pow_le {I : Type*} (S : Finset I)
    (a : I → ℝ) (V : I → ℂ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hA : 0 < ∑ i ∈ S, a i) (n : ℕ) :
    ‖∑ i ∈ S, (a i : ℂ) * V i‖ ^ (2 * (n + 1)) ≤
      (∑ i ∈ S, a i) ^ (2 * n) *
        (∑ i ∈ S, a i ^ 2) * (∑ i ∈ S, ‖V i‖ ^ (2 * (n + 1))) := by
  have hnorm : ‖∑ i ∈ S, (a i : ℂ) * V i‖ ≤ ∑ i ∈ S, a i * ‖V i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
    exact le_rfl
  have hJ := weighted_sum_pow_le S a (fun i => ‖V i‖) ha
    (fun _ _ => norm_nonneg _) hA n
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S a (fun i => ‖V i‖ ^ (n + 1))
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm (n + 1)
  have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (hpow.trans hJ) 2
  calc
    _ = (‖∑ i ∈ S, (a i : ℂ) * V i‖ ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm (n + 1) 2]
    _ ≤ ((∑ i ∈ S, a i) ^ n * ∑ i ∈ S, a i * ‖V i‖ ^ (n + 1)) ^ 2 := hsq
    _ = (∑ i ∈ S, a i) ^ (2 * n) *
        (∑ i ∈ S, a i * ‖V i‖ ^ (n + 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
    _ ≤ (∑ i ∈ S, a i) ^ (2 * n) *
        ((∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, (‖V i‖ ^ (n + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (pow_nonneg hA.le _)
    _ = _ := by
      simp only [← pow_mul, Nat.mul_comm (n + 1) 2]
      ring

/-- The first Hölder stage for a nonempty finite complex sum. -/
theorem korobov_norm_sum_pow_le_card {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (V : I → ℂ) (n : ℕ) :
    ‖∑ i ∈ S, V i‖ ^ (n + 1) ≤
      (S.card : ℝ) ^ n * ∑ i ∈ S, ‖V i‖ ^ (n + 1) := by
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := weighted_sum_pow_le S (fun _ => 1) (fun i => ‖V i‖)
    (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
    (by simpa only [sum_const, nsmul_eq_mul, mul_one] using hcard) n
  have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S V) (n + 1)
  apply hp.trans
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using h

#print axioms weighted_sum_pow_le
#print axioms norm_weighted_sum_pow_le

end LambertDigits.Primes.ShortSums
