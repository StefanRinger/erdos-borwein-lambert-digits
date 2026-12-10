import LambertDigits.Transcendence.LinearForms.HermitePartialFractions

/-!
# Contour decomposition for the actual rational interpolation kernel

Fixed partial fractions and the already established principal-part formulas
are combined. The denominator is a product of equal powers of distinct
linear factors; the numerator is an arbitrary complex polynomial.
-/

noncomputable section

open scoped BigOperators Classical
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

/-- Normalized positive principal-part exponents after reversing the finite index. -/
theorem hermite_partial_fractions_normalized {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (ha : Function.Injective a) (h : ℕ) :
    ∃ (q : ℂ[X]) (b : ι → Fin h → ℂ), ∀ w : ℂ, (∀ i, w ≠ a i) →
      P.eval w / (∏ i, (w - a i) ^ h) =
        q.eval w + ∑ i, ∑ j, b i j / (w - a i) ^ (j.val + 1) := by
  obtain ⟨q, b, hb⟩ := hermite_partial_fractions P a ha h
  refine ⟨q, fun i j => b i j.rev, fun w hw => ?_⟩
  rw [hb w hw]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- Integration of a fixed partial-fraction decomposition, retaining the polynomial quotient. -/
theorem hermite_rational_integral_eq_parts {ι : Type*} [Fintype ι]
    (P q : ℂ[X]) (a : ι → ℂ) (h : ℕ) (b : ι → Fin h → ℂ)
    (hdecomp : ∀ w : ℂ, (∀ i, w ≠ a i) →
      P.eval w / (∏ i, (w - a i) ^ h) =
        q.eval w + ∑ i, ∑ j, b i j / (w - a i) ^ (j.val + 1))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, ∀ w ∈ sphere c R, w ≠ a i) :
    (∮ w in C(c, R), f w * (P.eval w / (∏ i, (w - a i) ^ h))) =
      ∮ w in C(c, R), hermitePrincipalParts a h b f w := by
  have hi (i : ι) (j : Fin h) : CircleIntegrable
      (fun w => b i j * (f w / (w - a i) ^ (j.val + 1))) c R :=
    (continuousOn_const.mul (hf.continuous.continuousOn.div (by fun_prop)
      (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (ha i w hw))))).circleIntegrable hR
  have hip : CircleIntegrable (hermitePrincipalParts a h b f) c R :=
    CircleIntegrable.fun_sum _ (fun i _ =>
      CircleIntegrable.fun_sum _ (fun j _ => hi i j))
  have hiq : CircleIntegrable (fun w => f w * q.eval w) c R :=
    (hf.mul q.differentiable).continuous.continuousOn.circleIntegrable hR
  calc
    _ = ∮ w in C(c, R), f w * q.eval w + hermitePrincipalParts a h b f w := by
      apply circleIntegral.integral_congr hR
      intro w hw
      dsimp only
      rw [hdecomp w (fun i => ha i w hw), mul_add]
      congr 1
      unfold hermitePrincipalParts
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [circleIntegral.integral_add hiq hip,
        hermite_polynomial_quotient_integral hf q c hR, zero_add]

/-- Actual rational contour decomposition from the geometric conditions alone. -/
theorem hermite_rational_outer_eq_sum_inner {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (hainj : Function.Injective a) (h : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, a i ∈ ball c R) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, j ≠ i → a j ∉ closedBall (a i) (r i)) :
    (∮ w in C(c, R), f w * (P.eval w / (∏ i, (w - a i) ^ h))) =
      ∑ i, ∮ w in C(a i, r i), f w * (P.eval w / (∏ j, (w - a j) ^ h)) := by
  obtain ⟨q, b, hb⟩ := hermite_partial_fractions_normalized P a hainj h
  have havoid (i j : ι) (w : ℂ) (hw : w ∈ sphere (a i) (r i)) : w ≠ a j := by
    by_cases hij : j = i
    · subst j
      exact sphere_disjoint_ball.ne_of_mem hw (mem_ball_self (hr i))
    · exact ne_of_mem_of_not_mem (sphere_subset_closedBall hw) (hsep i j hij)
  rw [hermite_rational_integral_eq_parts P q a h b hb hf c hR
    (fun i w hw => sphere_disjoint_ball.ne_of_mem hw (ha i)),
    hermite_principal_parts_outer_eq_sum_inner a h b hf c hR ha r hr hsep]
  apply Finset.sum_congr rfl
  intro i _
  exact (hermite_rational_integral_eq_parts P q a h b hb hf (a i) (hr i).le
    (havoid i)).symm

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_partial_fractions_normalized
#print axioms LambertDigits.Transcendence.LinearForms.hermite_rational_integral_eq_parts
#print axioms LambertDigits.Transcendence.LinearForms.hermite_rational_outer_eq_sum_inner
