import LambertDigits.Transcendence.LinearForms.HermiteTaylor
import LambertDigits.Transcendence.LinearForms.HermitePolynomial

/-!
# Taylor replacement in the actual small contour

The already established fixed partial-fraction decomposition shows that
a small contour uses only the jets at its own node. The local Taylor
replacement therefore needs no additional removability assumption.
-/

noncomputable section

open scoped BigOperators Classical
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

/-- The local rational contour value depends only on jets below the pole order. -/
theorem hermite_rational_local_eq_of_jets {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (i : ι) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j, j ≠ i → a j ∉ closedBall (a i) r)
    (hjet : ∀ m < h, iteratedDeriv m f (a i) = iteratedDeriv m g (a i)) :
    (∮ w in C(a i, r), f w * (P.eval w / (∏ j, (w - a j) ^ h))) =
      ∮ w in C(a i, r), g w * (P.eval w / (∏ j, (w - a j) ^ h)) := by
  obtain ⟨q, b, hb⟩ := hermite_partial_fractions_normalized P a hainj h
  have havoid (j : ι) (w : ℂ) (hw : w ∈ sphere (a i) r) : w ≠ a j := by
    by_cases hij : j = i
    · subst j
      exact sphere_disjoint_ball.ne_of_mem hw (mem_ball_self hr)
    · exact ne_of_mem_of_not_mem (sphere_subset_closedBall hw) (hsep j hij)
  rw [hermite_rational_integral_eq_parts P q a h b hb hf (a i) hr.le havoid,
    hermite_rational_integral_eq_parts P q a h b hb hg (a i) hr.le havoid,
    hermite_principal_parts_single a h b hf i hr hsep,
    hermite_principal_parts_single a h b hg i hr hsep]
  apply Finset.sum_congr rfl
  intro m _
  rw [hjet m.val m.isLt]

/-- The concrete Taylor replacement follows from the actual established jet equalities. -/
theorem hermite_rational_local_eq_taylor {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (i : ι) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j, j ≠ i → a j ∉ closedBall (a i) r) :
    (∮ w in C(a i, r), f w * (P.eval w / (∏ j, (w - a j) ^ h))) =
      ∮ w in C(a i, r), hermiteTaylor f (a i) h w *
        (P.eval w / (∏ j, (w - a j) ^ h)) := by
  apply hermite_rational_local_eq_of_jets P a hainj h hf
    (hermiteTaylor_differentiable f (a i) h) i hr hsep
  intro m hm
  exact (hermiteTaylor_jet f (a i) h m hm).symm

/-- The product of node factors as an actual polynomial. -/
def hermiteNodePolynomial {ι : Type*} [Fintype ι] (a : ι → ℂ) (h : ℕ) : ℂ[X] :=
  ∏ i, (X - C (a i)) ^ h

@[simp] theorem hermiteNodePolynomial_eval {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (h : ℕ) (w : ℂ) :
    (hermiteNodePolynomial a h).eval w = ∏ i, (w - a i) ^ h := by
  simp [hermiteNodePolynomial, eval_prod]

/-- The pole-free kernel as a polynomial in the contour argument rather than the target argument. -/
def hermiteSourceKernelPolynomial (Q : ℂ[X]) (z : ℂ) : ℂ[X] :=
  ∑ n ∈ Q.support, ∑ j ∈ Finset.range n,
    C (Q.coeff n * z ^ (n - 1 - j)) * X ^ j

@[simp] theorem hermiteSourceKernelPolynomial_eval (Q : ℂ[X]) (z w : ℂ) :
    (hermiteSourceKernelPolynomial Q z).eval w = hermiteDifferenceKernel Q w z := by
  simp only [hermiteSourceKernelPolynomial, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, hermiteDifferenceKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The complete small-contour formula for the pole-free interpolation part. -/
theorem hermite_contour_eq_sum_taylor {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (r i)) (z : ℂ) :
    hermiteContourValue (hermiteNodePolynomial a h) f R z =
      ∑ i, (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(a i, r i), hermiteTaylor f (a i) h w *
          hermiteDifferenceKernel (hermiteNodePolynomial a h) w z /
            (hermiteNodePolynomial a h).eval w := by
  let Q := hermiteNodePolynomial a h
  have houter := hermite_rational_outer_eq_sum_inner
    (hermiteSourceKernelPolynomial Q z) a hainj h hf 0 hR ha r hr hsep
  have houter' : (∮ w in C(0, R), f w * hermiteDifferenceKernel Q w z / Q.eval w) =
      ∑ i, ∮ w in C(a i, r i), f w * hermiteDifferenceKernel Q w z / Q.eval w := by
    simpa only [hermiteSourceKernelPolynomial_eval, Q, hermiteNodePolynomial_eval,
      mul_div_assoc] using houter
  unfold hermiteContourValue
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    (∮ w in C(0, R), f w * hermiteDifferenceKernel Q w z / Q.eval w) = _
  rw [houter', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hlocal := hermite_rational_local_eq_taylor
    (hermiteSourceKernelPolynomial Q z) a hainj h hf i (hr i) (hsep i)
  simpa only [hermiteSourceKernelPolynomial_eval, Q, hermiteNodePolynomial_eval,
    mul_div_assoc] using hlocal

/-- The formula holds for the explicitly constructed interpolation polynomial. -/
theorem hermite_polynomial_eq_sum_taylor {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball (0 : ℂ) R) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (r i)) (z : ℂ) :
    (hermiteInterpolationPolynomial (hermiteNodePolynomial a h) f R).eval z =
      ∑ i, (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(a i, r i), hermiteTaylor f (a i) h w *
          hermiteDifferenceKernel (hermiteNodePolynomial a h) w z /
            (hermiteNodePolynomial a h).eval w := by
  have hQ : ∀ w ∈ sphere (0 : ℂ) R, (hermiteNodePolynomial a h).eval w ≠ 0 := by
    intro w hw
    rw [hermiteNodePolynomial_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _
      (sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hw (ha i))))
  rw [hermiteInterpolationPolynomial_eval _ f hR hf.continuous.continuousOn hQ z]
  exact hermite_contour_eq_sum_taylor a hainj h hf hR ha r hr hsep z

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_rational_local_eq_of_jets
#print axioms LambertDigits.Transcendence.LinearForms.hermite_rational_local_eq_taylor
#print axioms LambertDigits.Transcendence.LinearForms.hermiteNodePolynomial_eval
#print axioms LambertDigits.Transcendence.LinearForms.hermiteSourceKernelPolynomial_eval
#print axioms LambertDigits.Transcendence.LinearForms.hermite_contour_eq_sum_taylor
#print axioms LambertDigits.Transcendence.LinearForms.hermite_polynomial_eq_sum_taylor
