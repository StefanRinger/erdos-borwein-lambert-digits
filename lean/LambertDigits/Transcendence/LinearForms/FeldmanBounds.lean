import LambertDigits.Transcendence.LinearForms.DyadicClosure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

/-! # Analytic Feldman bounds without an additional factor log R

The quotient form of the Feldman polynomials is compared with a single
positive summand of the exponential series. Mathlib's Cauchy estimate
on the circle of radius one then gives the derivative bound.

This is the elementary estimate written out in Section of the proof
note. The global CW half-lattice step remains separate.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

/-- The numerator is estimated factor by factor before division. -/
theorem feldmanDelta_eval_norm_le_pow_div_factorial (R : ℕ) (z : ℂ) :
    ‖(feldmanDelta ℂ R).eval z‖ ≤
      (‖z‖ + (R : ℝ)) ^ R / (R.factorial : ℝ) := by
  rw [feldmanDelta_eval, norm_div, Complex.norm_natCast, norm_prod]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hprod :
      (∏ m ∈ Finset.range R, ‖z + (m : ℂ) + 1‖) ≤
        ∏ _m ∈ Finset.range R, (‖z‖ + (R : ℝ)) := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro m hm
    have hmR : (m : ℝ) + 1 ≤ R := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    have hinner := norm_add_le z (m : ℂ)
    have houter := norm_add_le (z + (m : ℂ)) (1 : ℂ)
    rw [Complex.norm_natCast] at hinner
    simp only [norm_one] at houter
    linarith
  simpa only [Finset.prod_const, Finset.card_range] using hprod

/-- A positive summand of the exponential series removes the
otherwise harmful additional factor log R in the exponent. -/
theorem feldmanDelta_eval_norm_le_exp (R : ℕ) (z : ℂ) :
    ‖(feldmanDelta ℂ R).eval z‖ ≤ Real.exp (‖z‖ + (R : ℝ)) := by
  exact (feldmanDelta_eval_norm_le_pow_div_factorial R z).trans
    (Real.pow_div_factorial_le_exp (‖z‖ + (R : ℝ))
      (add_nonneg (norm_nonneg z) (Nat.cast_nonneg R)) R)

/-- Translation and positive powers preserve the linear exponential form. -/
theorem dyadicFeldmanBasis_eval_norm_le_exp (R M : ℕ)
    (i : Fin R × Fin M) (z : ℂ) :
    ‖(dyadicFeldmanBasis (F := ℂ) R M i).eval z‖ ≤
      Real.exp ((((i.2 : ℕ) : ℝ) + 1) *
        (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ))) := by
  have hshift : ‖z + ((i.1 : ℕ) : ℂ)‖ ≤ ‖z‖ + ((i.1 : ℕ) : ℝ) := by
    simpa only [Complex.norm_natCast] using norm_add_le z ((i.1 : ℕ) : ℂ)
  have hbase : ‖(feldmanDelta ℂ R).eval (z + ((i.1 : ℕ) : ℂ))‖ ≤
      Real.exp (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ)) := by
    apply (feldmanDelta_eval_norm_le_exp R _).trans
    exact Real.exp_le_exp.mpr (by linarith)
  simp only [dyadicFeldmanBasis, eval_pow, eval_comp, eval_add, eval_X,
    eval_C, norm_pow]
  calc
    ‖(feldmanDelta ℂ R).eval (z + ((i.1 : ℕ) : ℂ))‖ ^ ((i.2 : ℕ) + 1) ≤
        Real.exp (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ)) ^ ((i.2 : ℕ) + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hbase _
    _ = Real.exp ((((i.2 : ℕ) : ℝ) + 1) *
        (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.exp_nat_mul (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ))
          ((i.2 : ℕ) + 1)).symm

/-- A uniform bound for all R M basis elements. -/
theorem dyadicFeldmanBasis_eval_norm_le_exp_uniform (R M : ℕ)
    (i : Fin R × Fin M) (z : ℂ) :
    ‖(dyadicFeldmanBasis (F := ℂ) R M i).eval z‖ ≤
      Real.exp ((M : ℝ) * (‖z‖ + 2 * (R : ℝ))) := by
  apply (dyadicFeldmanBasis_eval_norm_le_exp R M i z).trans
  apply Real.exp_le_exp.mpr
  have hi : ((i.1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.le_of_lt i.1.isLt
  have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt i.2.isLt
  have hbase : 0 ≤ ‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ) := by positivity
  calc
    (((i.2 : ℕ) : ℝ) + 1) * (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ)) ≤
        (M : ℝ) * (‖z‖ + ((i.1 : ℕ) : ℝ) + (R : ℝ)) :=
      mul_le_mul_of_nonneg_right hj hbase
    _ ≤ (M : ℝ) * (‖z‖ + 2 * (R : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)

/-- A small adapter between iterated analytic and algebraic
polynomial differentiation; the single derivative comes from Mathlib. -/
theorem polynomial_iteratedDeriv_eq_eval_iterate (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) =
      fun z => ((Polynomial.derivative^[n]) P).eval z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      simp only [Polynomial.deriv, Function.iterate_succ_apply']

/-- Cauchy at radius one: every derivative order with exactly r!
as prefactor and without an additional factor log R in the exponent. -/
theorem dyadicFeldmanBasis_derivative_eval_norm_le (R M : ℕ)
    (i : Fin R × Fin M) (r : ℕ) (z : ℂ) :
    ‖((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := ℂ) R M i)).eval z‖ ≤
      (r.factorial : ℝ) * Real.exp ((M : ℝ) * (‖z‖ + 2 * (R : ℝ) + 1)) := by
  have hC : ∀ w ∈ Metric.sphere z 1,
      ‖(dyadicFeldmanBasis (F := ℂ) R M i).eval w‖ ≤
        Real.exp ((M : ℝ) * (‖z‖ + 2 * (R : ℝ) + 1)) := by
    intro w hw
    have hdist : dist w z = 1 := Metric.mem_sphere.mp hw
    have hnorm : ‖w‖ ≤ ‖z‖ + 1 := norm_le_norm_add_const_of_dist_le hdist.le
    apply (dyadicFeldmanBasis_eval_norm_le_exp_uniform R M i w).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (f := fun w => (dyadicFeldmanBasis (F := ℂ) R M i).eval w)
    (c := z) (R := 1) r (by norm_num)
    (dyadicFeldmanBasis (F := ℂ) R M i).differentiable.diffContOnCl hC
  simpa only [polynomial_iteratedDeriv_eq_eval_iterate, one_pow, div_one] using h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_norm_le_pow_div_factorial
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_norm_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_eval_norm_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_eval_norm_le_exp_uniform
#print axioms LambertDigits.Transcendence.LinearForms.polynomial_iteratedDeriv_eq_eval_iterate
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_derivative_eval_norm_le
