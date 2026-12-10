import LambertDigits.Transcendence.LinearForms.HermiteContour
import Mathlib.Analysis.Complex.AbsMax

/-!
# The actual contour polynomial and the maximum principle

The interpolation part is defined as a finite sum of complex polynomials.
Its coefficients are individual safe outer-circle values. Extending
a boundary bound to the interior is therefore an actual maximum-principle
step, not an assumption about target points on small circles.
-/

noncomputable section

open scoped BigOperators
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

def hermiteInterpolationPolynomial (Q : ℂ[X]) (f : ℂ → ℂ) (R : ℝ) : ℂ[X] :=
  ∑ n ∈ Q.support, ∑ j ∈ Finset.range n,
    C (Q.coeff n * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(0, R), f w * w ^ j / Q.eval w)) * X ^ (n - 1 - j)

/-- The entire outer contour value is the evaluation of the constructed polynomial. -/
theorem hermiteInterpolationPolynomial_eval (Q : ℂ[X]) (f : ℂ → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere (0 : ℂ) R))
    (hQ : ∀ w ∈ sphere (0 : ℂ) R, Q.eval w ≠ 0) (z : ℂ) :
    (hermiteInterpolationPolynomial Q f R).eval z = hermiteContourValue Q f R z := by
  classical
  have hi (n j : ℕ) : CircleIntegrable
      (fun w => f w * (Q.coeff n * (w ^ j * z ^ (n - 1 - j))) / Q.eval w) 0 R :=
    ((hf.mul (by fun_prop)).div Q.differentiable.continuous.continuousOn hQ).circleIntegrable hR
  have hin (n : ℕ) : CircleIntegrable
      (fun w => ∑ j ∈ Finset.range n,
        f w * (Q.coeff n * (w ^ j * z ^ (n - 1 - j))) / Q.eval w) 0 R := by
    exact CircleIntegrable.fun_sum _ (fun j _ => hi n j)
  have ht (n j : ℕ) :
      (∮ w in C(0, R), f w * (Q.coeff n * (w ^ j * z ^ (n - 1 - j))) / Q.eval w) =
        (Q.coeff n * z ^ (n - 1 - j)) *
          (∮ w in C(0, R), f w * w ^ j / Q.eval w) := by
    have hfun :
        (fun w => f w * (Q.coeff n * (w ^ j * z ^ (n - 1 - j))) / Q.eval w) =
        (fun w => (Q.coeff n * z ^ (n - 1 - j)) * (f w * w ^ j / Q.eval w)) := by
      funext w
      ring
    rw [hfun, circleIntegral.integral_const_mul]
  symm
  unfold hermiteContourValue hermiteDifferenceKernel
  simp_rw [Finset.mul_sum, Finset.sum_div]
  rw [circleIntegral.integral_fun_sum (fun n _ => hin n), Finset.mul_sum]
  simp only [hermiteInterpolationPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro n _
  rw [circleIntegral.integral_fun_sum (fun j _ => hi n j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ht]
  ring

/-- The maximum principle for an actual complex polynomial on the closed disk. -/
theorem hermite_polynomial_bound_closedBall (P : ℂ[X]) {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖P.eval z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) R) isBounded_ball P.differentiable.diffContOnCl
  · intro w hw
    apply hbound w
    simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hw
  · simpa only [closure_ball (0 : ℂ) hR.ne', mem_closedBall, dist_zero_right] using hz

/-- Safe transfer of the contour polynomial boundary bound to all interior target points. -/
theorem hermite_contour_bound_closedBall (Q : ℂ[X]) (f : ℂ → ℂ) {R r C : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere (0 : ℂ) R))
    (hQ : ∀ w ∈ sphere (0 : ℂ) R, Q.eval w ≠ 0) (hr : 0 < r)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖hermiteContourValue Q f R z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖hermiteContourValue Q f R z‖ ≤ C := by
  rw [← hermiteInterpolationPolynomial_eval Q f hR hf hQ z]
  apply hermite_polynomial_bound_closedBall _ hr _ hz
  intro w hw
  rw [hermiteInterpolationPolynomial_eval Q f hR hf hQ w]
  exact hbound w hw

/-- The outer Cauchy formula with an actual polynomial as its interpolation part. -/
theorem hermite_polynomial_cauchy_formula (Q : ℂ[X]) (f : ℂ → ℂ) {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R))
    (hQ : ∀ w ∈ sphere (0 : ℂ) R, Q.eval w ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    f z = (hermiteInterpolationPolynomial Q f R).eval z +
      Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, R), f w / (Q.eval w * (w - z))) := by
  rw [hermiteInterpolationPolynomial_eval Q f hR.le
    (hf.continuousOn_ball.mono sphere_subset_closedBall) hQ]
  exact hermite_outer_cauchy_formula Q f hR hf hQ hz

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermiteInterpolationPolynomial_eval
#print axioms LambertDigits.Transcendence.LinearForms.hermite_polynomial_bound_closedBall
#print axioms LambertDigits.Transcendence.LinearForms.hermite_contour_bound_closedBall
#print axioms LambertDigits.Transcendence.LinearForms.hermite_polynomial_cauchy_formula
