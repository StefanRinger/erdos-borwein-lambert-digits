import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# A pole-free difference kernel for the Hermite contour route

Small contours are not used here
at singular target points. All formulas are independent of Baker.
-/

noncomputable section

open scoped BigOperators
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

def hermiteDifferenceKernel (Q : ℂ[X]) (w z : ℂ) : ℂ :=
  ∑ n ∈ Q.support, Q.coeff n * ∑ j ∈ Finset.range n, w ^ j * z ^ (n - 1 - j)

/-- The kernel is defined without division even at the diagonal point w=z. -/
theorem hermiteDifferenceKernel_mul (Q : ℂ[X]) (w z : ℂ) :
    hermiteDifferenceKernel Q w z * (w - z) = Q.eval w - Q.eval z := by
  unfold hermiteDifferenceKernel
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, geom_sum₂_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]

def hermiteKernelPolynomial (Q : ℂ[X]) (w : ℂ) : ℂ[X] :=
  ∑ n ∈ Q.support, ∑ j ∈ Finset.range n,
    C (Q.coeff n * w ^ j) * X ^ (n - 1 - j)

theorem hermiteKernelPolynomial_eval (Q : ℂ[X]) (w z : ℂ) :
    (hermiteKernelPolynomial Q w).eval z = hermiteDifferenceKernel Q w z := by
  simp [hermiteKernelPolynomial, hermiteDifferenceKernel,
    Polynomial.eval_finsetSum, Finset.mul_sum, mul_assoc]

/-- Pointwise algebraic Cauchy decomposition on the safe outer circle. -/
theorem hermite_kernel_decompose (Q : ℂ[X]) (w z v : ℂ)
    (hQ : Q.eval w ≠ 0) (hwz : w - z ≠ 0) :
    v / (w - z) = v * hermiteDifferenceKernel Q w z / Q.eval w +
      Q.eval z * (v / (Q.eval w * (w - z))) := by
  have h := hermiteDifferenceKernel_mul Q w z
  field_simp [hQ, hwz]
  linear_combination -v * h

/-- Outer contour value whose polynomial representation is used subsequently. -/
def hermiteContourValue (Q : ℂ[X]) (f : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ w in C(0, R), f w * hermiteDifferenceKernel Q w z / Q.eval w

theorem hermite_outer_cauchy_formula (Q : ℂ[X]) (f : ℂ → ℂ) {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R))
    (hQ : ∀ w ∈ sphere (0 : ℂ) R, Q.eval w ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    f z = hermiteContourValue Q f R z +
      Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, R), f w / (Q.eval w * (w - z))) := by
  have hwz : ∀ w ∈ sphere (0 : ℂ) R, w - z ≠ 0 := by
    intro w hw heq
    have he : w = z := sub_eq_zero.mp heq
    subst w
    have hz' : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hw' : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hw
    linarith
  have hfc : ContinuousOn f (sphere (0 : ℂ) R) :=
    hf.continuousOn_ball.mono sphere_subset_closedBall
  have hkc : Continuous (fun w : ℂ => hermiteDifferenceKernel Q w z) := by
    unfold hermiteDifferenceKernel
    fun_prop
  have hc₁ : ContinuousOn
      (fun w => f w * hermiteDifferenceKernel Q w z / Q.eval w) (sphere (0 : ℂ) R) :=
    (hfc.mul hkc.continuousOn).div Q.differentiable.continuous.continuousOn hQ
  have hc₂ : ContinuousOn (fun w => f w / (Q.eval w * (w - z))) (sphere (0 : ℂ) R) :=
    hfc.div (Q.differentiable.continuous.continuousOn.mul (by fun_prop))
      (fun w hw => mul_ne_zero (hQ w hw) (hwz w hw))
  have hi₁ := hc₁.circleIntegrable hR.le
  have hi₂ : CircleIntegrable
      (fun w => Q.eval z * (f w / (Q.eval w * (w - z)))) 0 R :=
    (continuousOn_const.mul hc₂).circleIntegrable hR.le
  have hsplit : (∮ w in C(0, R), f w / (w - z)) =
      (∮ w in C(0, R), f w * hermiteDifferenceKernel Q w z / Q.eval w) +
        Q.eval z * (∮ w in C(0, R), f w / (Q.eval w * (w - z))) := by
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add hi₁ hi₂]
    apply circleIntegral.integral_congr hR.le
    intro w hw
    exact hermite_kernel_decompose Q w z (f w) (hQ w hw) (hwz w hw)
  have hcauchy := hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  have hcauchy' : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(0, R), f w / (w - z)) = f z := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hcauchy
  rw [← hcauchy', hsplit]
  unfold hermiteContourValue
  ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermiteDifferenceKernel_mul
#print axioms LambertDigits.Transcendence.LinearForms.hermiteKernelPolynomial_eval
#print axioms LambertDigits.Transcendence.LinearForms.hermite_kernel_decompose
#print axioms LambertDigits.Transcendence.LinearForms.hermite_outer_cauchy_formula
