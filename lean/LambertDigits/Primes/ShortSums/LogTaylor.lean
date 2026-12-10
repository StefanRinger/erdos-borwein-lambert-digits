import LambertDigits.Primes.ShortSums.KusminPhase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite logarithm Taylor remainder without a series assumption -/

noncomputable section
open Finset Set Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def logTaylor (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)

theorem logTaylor_zero (k : ℕ) : logTaylor k 0 = 0 := by
  simp [logTaylor]

theorem hasDerivAt_logTaylor (k : ℕ) (x : ℝ) :
    HasDerivAt (logTaylor k) (∑ j ∈ Finset.range k, (-x) ^ j) x := by
  have hterm (j : ℕ) :
      HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ j * y ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        ((-x) ^ j) x := by
    have hn : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine (((hasDerivAt_pow (j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const
      ((j + 1 : ℕ) : ℝ)).congr_deriv ?_
    simp [field, ← mul_pow, mul_comm]
  exact HasDerivAt.fun_sum (fun j _ => hterm j)

theorem hasDerivAt_log_sub_logTaylor (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y) - logTaylor k y)
      ((-x) ^ k / (1 + x)) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hlog := ((hasDerivAt_id x).const_add 1).log hx1
  refine (hlog.sub (hasDerivAt_logTaylor k x)).congr_deriv ?_
  have hgeom := geom_sum_mul_neg (-x) k
  simp only [sub_neg_eq_add] at hgeom
  change 1 / (1 + x) - (∑ j ∈ Finset.range k, (-x) ^ j) = (-x) ^ k / (1 + x)
  field_simp
  nlinarith [hgeom]

/-- The factor 1/(k+1) is intentionally unnecessary; this remainder
already suffices for the complete later N^(4/5) budget. -/
theorem abs_log_sub_logTaylor_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - logTaylor k x| ≤ x ^ (k + 1) := by
  let F : ℝ → ℝ := fun y => Real.log (1 + y) - logTaylor k y
  have hderiv (y : ℝ) (hy : y ∈ Icc 0 x) :
      HasDerivAt F ((-y) ^ k / (1 + y)) y :=
    hasDerivAt_log_sub_logTaylor k (by linarith [hy.1])
  have hnorm (y : ℝ) (hy : y ∈ Icc 0 x) : ‖deriv F y‖ ≤ x ^ k := by
    rw [(hderiv y hy).deriv, Real.norm_eq_abs, abs_div, abs_pow,
      abs_neg, abs_of_nonneg hy.1, abs_of_pos (by linarith [hy.1] : 0 < 1 + y)]
    calc
      y ^ k / (1 + y) ≤ y ^ k :=
        div_le_self (pow_nonneg hy.1 _) (by linarith [hy.1])
      _ ≤ x ^ k := pow_le_pow_left₀ hy.1 hy.2 k
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hderiv y hy).differentiableAt) hnorm (convex_Icc 0 x)
    (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  simpa only [F, logTaylor_zero, Real.log_one, add_zero, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hx, pow_succ] using h

theorem abs_log_shift_sub_logTaylor_le (k : ℕ) {v h : ℝ}
    (hv : 0 < v) (hh : 0 ≤ h) :
    |Real.log (v + h) - (Real.log v + logTaylor k (h / v))| ≤
      (h / v) ^ (k + 1) := by
  have hratio : 0 ≤ h / v := div_nonneg hh hv.le
  have hid : v + h = v * (1 + h / v) := by field_simp
  rw [hid, Real.log_mul hv.ne' (by positivity : 1 + h / v ≠ 0)]
  convert abs_log_sub_logTaylor_le k hratio using 1
  congr 1
  ring

#print axioms hasDerivAt_log_sub_logTaylor
#print axioms abs_log_sub_logTaylor_le
#print axioms abs_log_shift_sub_logTaylor_le

end LambertDigits.Primes.ShortSums
