import LambertDigits.Transcendence.LinearForms.HermiteMainTerms

/-!
# Finite principal-part decomposition of circle integrals

Interior poles are handled by the established off-center Cauchy formula;
poles outside the closed disk are handled by Cauchy--Goursat. This component
separates analytic integration exactly from finite algebraic partial-fraction
decomposition.
-/

noncomputable section

open scoped BigOperators
open Complex Metric Set Polynomial

namespace LambertDigits.Transcendence.LinearForms

/-- A principal part whose pole lies outside the closed disk contributes nothing. -/
theorem hermite_principal_part_outside {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a c : ℂ) {R : ℝ} (hR : 0 ≤ R) (ha : a ∉ closedBall c R) (n : ℕ) :
    (∮ w in C(c, R), f w / (w - a) ^ (n + 1)) = 0 := by
  have hd : DifferentiableOn ℂ (fun w => f w / (w - a) ^ (n + 1)) (closedBall c R) := by
    refine hf.differentiableOn.div (by fun_prop) ?_
    intro w hw
    exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw ha))
  exact (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hR

/-- Finite weighted principal parts over a fixed pole set. -/
def hermitePrincipalParts {ι : Type*} [Fintype ι] (a : ι → ℂ) (h : ℕ)
    (b : ι → Fin h → ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ i, ∑ j, b i j * (f w / (w - a i) ^ (j.val + 1))

/-- A pole-free contour permits the actual interchange of the finite sums. -/
theorem hermite_principal_parts_integral {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (h : ℕ) (b : ι → Fin h → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, ∀ w ∈ sphere c R, w ≠ a i) :
    (∮ w in C(c, R), hermitePrincipalParts a h b f w) =
      ∑ i, ∑ j, b i j * (∮ w in C(c, R), f w / (w - a i) ^ (j.val + 1)) := by
  classical
  have hi (i : ι) (j : Fin h) : CircleIntegrable
      (fun w => b i j * (f w / (w - a i) ^ (j.val + 1))) c R :=
    (continuousOn_const.mul (hf.continuous.continuousOn.div (by fun_prop)
      (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (ha i w hw))))).circleIntegrable hR
  unfold hermitePrincipalParts
  rw [circleIntegral.integral_fun_sum (fun i _ =>
    CircleIntegrable.fun_sum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [circleIntegral.integral_fun_sum (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact circleIntegral.integral_const_mul _ _ _ _

/-- A circle enclosing every pole integrates the finite principal parts exactly. -/
theorem hermite_principal_parts_inside {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (h : ℕ) (b : ι → Fin h → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball c R) :
    (∮ w in C(c, R), hermitePrincipalParts a h b f w) =
      ∑ i, ∑ j, b i j *
        ((2 * Real.pi * Complex.I / j.val.factorial : ℂ) * iteratedDeriv j.val f (a i)) := by
  rw [hermite_principal_parts_integral a h b hf c hR
    (fun i w hw => sphere_disjoint_ball.ne_of_mem hw (ha i))]
  congr 1
  funext i
  congr 1
  funext j
  rw [hermite_principal_part_derivative hf (a i) c (ha i) j.val]

/-- A small circle encloses exactly its corresponding pole; every other principal part vanishes. -/
theorem hermite_principal_parts_single {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (h : ℕ) (b : ι → Fin h → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (i : ι) {r : ℝ} (hr : 0 < r)
    (ha : ∀ j, j ≠ i → a j ∉ closedBall (a i) r) :
    (∮ w in C(a i, r), hermitePrincipalParts a h b f w) =
      ∑ j, b i j *
        ((2 * Real.pi * Complex.I / j.val.factorial : ℂ) * iteratedDeriv j.val f (a i)) := by
  classical
  have havoid (j : ι) (w : ℂ) (hw : w ∈ sphere (a i) r) : w ≠ a j := by
    by_cases hj : j = i
    · subst j
      exact sphere_disjoint_ball.ne_of_mem hw (mem_ball_self hr)
    · exact ne_of_mem_of_not_mem (sphere_subset_closedBall hw) (ha j hj)
  rw [hermite_principal_parts_integral a h b hf (a i) hr.le havoid]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hermite_principal_part_derivative hf (a i) (a i) (mem_ball_self hr) j.val]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro m _
    rw [hermite_principal_part_outside hf (a j) (a i) hr.le (ha j hji) m.val, mul_zero]
  · simp

/-- The outer contour equals the sum of the isolating small contours, for all finite principal parts. -/
theorem hermite_principal_parts_outer_eq_sum_inner {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (h : ℕ) (b : ι → Fin h → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball c R) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (r i)) :
    (∮ w in C(c, R), hermitePrincipalParts a h b f w) =
      ∑ i, ∮ w in C(a i, r i), hermitePrincipalParts a h b f w := by
  rw [hermite_principal_parts_inside a h b hf c hR ha]
  apply Finset.sum_congr rfl
  intro i _
  exact (hermite_principal_parts_single a h b hf i (hr i) (hsep i)).symm

/-- The polynomial quotient is retained: Cauchy proves that its integral is zero. -/
theorem hermite_polynomial_quotient_integral {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (P : ℂ[X]) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∮ w in C(c, R), f w * P.eval w) = 0 := by
  exact (hf.mul P.differentiable).diffContOnCl.circleIntegral_eq_zero hR

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_part_outside
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_parts_integral
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_parts_inside
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_parts_single
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_parts_outer_eq_sum_inner
#print axioms LambertDigits.Transcendence.LinearForms.hermite_polynomial_quotient_integral
