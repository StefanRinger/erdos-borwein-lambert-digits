import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Canonical zero contributions in the local Landau lemma

Mathlib's canonical factor is the inverse of the Blaschke factor.
The signs are therefore checked explicitly in the derivative.
-/

noncomputable section
open Complex Metric Set
open scoped ComplexConjugate

namespace LambertDigits.Primes.ShortSums

theorem canonicalFactor_logDeriv_zero {r : ℝ} {a : ℂ}
    (hr : 0 < r) (ha : a ≠ 0) :
    logDeriv (Complex.canonicalFactor r a) 0 =
      1 / a - conj a / (r : ℂ) ^ (2 : ℕ) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : (r : ℂ) ^ (2 : ℕ) - conj a * 0 ≠ 0 := by simp [hrC]
  have hd : (r : ℂ) * (0 - a) ≠ 0 := by simp [hrC, ha]
  rw [Complex.canonicalFactor_def, logDeriv_fun_div 0 hn hd (by fun_prop) (by fun_prop)]
  simp only [logDeriv_apply, deriv_const_sub, deriv_const_mul_id,
    deriv_const_mul_field, deriv_sub_const, deriv_id'', mul_one, mul_zero,
    sub_zero, zero_sub]
  field_simp
  ring

/-- Real part of a zero contribution, without its multiplicity. -/
def zerosContribution (r : ℝ) (a : ℂ) : ℝ :=
  (-(1 / a) + conj a / (r : ℂ) ^ (2 : ℕ)).re

theorem zeros_contribution_eq (r : ℝ) (a : ℂ) :
    zerosContribution r a = (-a.re) * (1 / ‖a‖ ^ (2 : ℕ) - 1 / r ^ (2 : ℕ)) := by
  rw [zerosContribution, ← Complex.ofReal_pow, Complex.add_re, Complex.neg_re,
    one_div, Complex.inv_re, Complex.div_ofReal_re, Complex.conj_re,
    Complex.normSq_eq_norm_sq]
  ring

theorem zeros_contribution_nonneg {r : ℝ} {a : ℂ}
    (ha : a ≠ 0) (har : ‖a‖ < r) (hare : a.re ≤ 0) :
    0 ≤ zerosContribution r a := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hi : 1 / r ^ (2 : ℕ) ≤ 1 / ‖a‖ ^ (2 : ℕ) :=
    one_div_le_one_div_of_le (sq_pos_of_pos hn) (by nlinarith)
  rw [zeros_contribution_eq]
  exact mul_nonneg (neg_nonneg.mpr hare) (sub_nonneg.mpr hi)

theorem zeros_contribution_neg_real {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    zerosContribution r (-(d : ℂ)) = 1 / d - d / r ^ (2 : ℕ) := by
  rw [zeros_contribution_eq]
  simp only [Complex.neg_re, Complex.ofReal_re, neg_neg, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  field_simp

#print axioms canonicalFactor_logDeriv_zero
#print axioms zeros_contribution_nonneg
#print axioms zeros_contribution_neg_real

end LambertDigits.Primes.ShortSums
