import LambertDigits.Transcendence.LinearForms.AnalyticJets

/-! Higher ordinary derivatives of the entire jet family. -/

noncomputable section
open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

theorem polynomial_exponential_iteratedDeriv (P : ℂ[X]) (a : ℂ)
    (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w => P.eval w * Complex.exp (a * w)) z =
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) *
        (((Polynomial.derivative^[v]) P).eval z) * a ^ (m - v) *
          Complex.exp (a * z) := by
  rw [iteratedDeriv_fun_mul
    P.differentiable.contDiff.contDiffAt (by fun_prop)]
  simp only [polynomial_iteratedDeriv_eval, iteratedDeriv_cexp_const_mul, mul_assoc]

theorem exponentialPolynomialJet_iteratedDeriv {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (c ell : ι → ℂ) (b : ℂ) (r k m : ℕ) (z : ℂ) :
    iteratedDeriv m (exponentialPolynomialJet P c ell b r k) z =
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * b ^ (m - v) *
        exponentialPolynomialJet P c ell b (r + v) (k + (m - v)) z := by
  classical
  have hterm (i : ι) :
      iteratedDeriv m
        (fun w => c i * (((Polynomial.derivative^[r]) (P i)).eval w) *
          ell i ^ k * Complex.exp (b * ell i * w)) z =
        ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * b ^ (m - v) *
          (c i * (((Polynomial.derivative^[r + v]) (P i)).eval z) *
            ell i ^ (k + (m - v)) * Complex.exp (b * ell i * z)) := by
    have heq : (fun w => c i * (((Polynomial.derivative^[r]) (P i)).eval w) *
          ell i ^ k * Complex.exp (b * ell i * w)) =
        (fun w => (c i * ell i ^ k) *
          ((((Polynomial.derivative^[r]) (P i)).eval w) *
            Complex.exp ((b * ell i) * w))) := by
      funext w
      ring
    rw [heq, iteratedDeriv_const_mul_field, polynomial_exponential_iteratedDeriv,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    have hd : (Polynomial.derivative^[v]) ((Polynomial.derivative^[r]) (P i)) =
        (Polynomial.derivative^[r + v]) (P i) := by
      rw [Nat.add_comm r v, Function.iterate_add_apply]
    rw [hd, mul_pow, pow_add]
    ring
  have hsmooth (i : ι) : ContDiffAt ℂ m
      (fun w => c i * (((Polynomial.derivative^[r]) (P i)).eval w) *
        ell i ^ k * Complex.exp (b * ell i * w)) z := by
    apply ContDiff.contDiffAt
    apply Differentiable.contDiff
    fun_prop
  calc
    _ = ∑ i, ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * b ^ (m - v) *
        (c i * (((Polynomial.derivative^[r + v]) (P i)).eval z) *
          ell i ^ (k + (m - v)) * Complex.exp (b * ell i * z)) := by
      unfold exponentialPolynomialJet
      rw [iteratedDeriv_fun_sum (fun i _ => hsmooth i)]
      exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ v ∈ Finset.range (m + 1), ∑ i, (m.choose v : ℂ) * b ^ (m - v) *
        (c i * (((Polynomial.derivative^[r + v]) (P i)).eval z) *
          ell i ^ (k + (m - v)) * Complex.exp (b * ell i * z)) :=
      Finset.sum_comm
    _ = _ := by simp only [exponentialPolynomialJet, Finset.mul_sum]

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.polynomial_exponential_iteratedDeriv
#print axioms LambertDigits.Transcendence.LinearForms.exponentialPolynomialJet_iteratedDeriv
