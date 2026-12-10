import LambertDigits.Transcendence.LinearForms.Basis
import LambertDigits.Transcendence.LinearForms.FeldmanIntegrality
import LambertDigits.Transcendence.LinearForms.FeldmanBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Entire exponential-polynomial jets and their ordinary derivatives. -/

noncomputable section
open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

def exponentialPolynomialJet {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (c ell : ι → ℂ) (b : ℂ) (r k : ℕ) (z : ℂ) : ℂ :=
  ∑ i, c i * (((Polynomial.derivative^[r]) (P i)).eval z) *
    ell i ^ k * Complex.exp (b * ell i * z)

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (m : ℕ) :
    iteratedDeriv m P.eval = ((Polynomial.derivative^[m]) P).eval :=
  polynomial_iteratedDeriv_eq_eval_iterate P m

theorem exponentialPolynomialJet_contDiff {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (c ell : ι → ℂ) (b : ℂ) (r k : ℕ) :
    ContDiff ℂ ⊤ (exponentialPolynomialJet P c ell b r k) := by
  apply Differentiable.contDiff
  unfold exponentialPolynomialJet
  fun_prop

theorem exponentialPolynomialJet_hasDerivAt {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (c ell : ι → ℂ) (b : ℂ) (r k : ℕ) (z : ℂ) :
    HasDerivAt (exponentialPolynomialJet P c ell b r k)
      (exponentialPolynomialJet P c ell b (r + 1) k z +
        b * exponentialPolynomialJet P c ell b r (k + 1) z) z := by
  have ht (i : ι) :=
    (((((Polynomial.derivative^[r]) (P i)).hasDerivAt z).const_mul (c i)).mul_const
      (ell i ^ k)).mul
      (((hasDerivAt_id z).const_mul (b * ell i)).cexp)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i)
  convert hs using 1 <;> try rfl
  unfold exponentialPolynomialJet
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [Function.iterate_succ_apply', pow_succ, id_eq]
  ring

theorem exponentialPolynomialJet_deriv {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (c ell : ι → ℂ) (b : ℂ) (r k : ℕ) (z : ℂ) :
    deriv (exponentialPolynomialJet P c ell b r k) z =
      exponentialPolynomialJet P c ell b (r + 1) k z +
        b * exponentialPolynomialJet P c ell b r (k + 1) z :=
  (exponentialPolynomialJet_hasDerivAt P c ell b r k z).deriv

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.polynomial_iteratedDeriv_eval
#print axioms LambertDigits.Transcendence.LinearForms.exponentialPolynomialJet_contDiff
#print axioms LambertDigits.Transcendence.LinearForms.exponentialPolynomialJet_hasDerivAt
#print axioms LambertDigits.Transcendence.LinearForms.exponentialPolynomialJet_deriv
