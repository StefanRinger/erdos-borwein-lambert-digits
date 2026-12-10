import LambertDigits.Transcendence.LinearForms.HermiteContour
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Off-center Cauchy formula for principal parts

Iterating the division remainder, continuously extended at the node,
preserves entire functions. Each division step removes a pure principal
part with vanishing circle integral.
-/

noncomputable section

open scoped BigOperators
open Complex Metric Set Function

namespace LambertDigits.Transcendence.LinearForms

/-- An entire division remainder remains entire, including at the extension point. -/
theorem hermite_dslope_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  intro z
  by_cases hz : z = a
  · subst z
    obtain ⟨p, hp⟩ := hf.analyticAt a
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  · exact (differentiableAt_dslope_of_ne hz).mpr (hf z)

/-- One division step leaves the higher principal-part value unchanged. -/
theorem hermite_principal_part_step {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ w ∈ sphere c R, w ≠ a) (n : ℕ) :
    (∮ w in C(c, R), f w / (w - a) ^ (n + 2)) =
      ∮ w in C(c, R), dslope f a w / (w - a) ^ (n + 1) := by
  have hne : ∀ w ∈ sphere c R, w - a ≠ 0 := fun w hw => sub_ne_zero.mpr (ha w hw)
  have hi₁ : CircleIntegrable (fun w => dslope f a w / (w - a) ^ (n + 1)) c R :=
    ((hermite_dslope_differentiable hf a).continuous.continuousOn.div
      (by fun_prop) (fun w hw => pow_ne_zero _ (hne w hw))).circleIntegrable hR
  have hi₂ : CircleIntegrable (fun w => f a / (w - a) ^ (n + 2)) c R :=
    (continuousOn_const.div (by fun_prop)
      (fun w hw => pow_ne_zero _ (hne w hw))).circleIntegrable hR
  have hzero : (∮ w in C(c, R), ((w - a) ^ (n + 2))⁻¹) = 0 := by
    simpa only [zpow_neg, zpow_natCast] using
      circleIntegral.integral_sub_zpow_of_ne (n := -((n + 2 : ℕ) : ℤ)) (by omega) c a R
  calc
    (∮ w in C(c, R), f w / (w - a) ^ (n + 2)) =
        ∮ w in C(c, R), dslope f a w / (w - a) ^ (n + 1) +
          f a / (w - a) ^ (n + 2) := by
      apply circleIntegral.integral_congr hR
      intro w hw
      dsimp only
      rw [dslope_of_ne f (ha w hw)]
      simp only [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne w hw]
      ring
    _ = (∮ w in C(c, R), dslope f a w / (w - a) ^ (n + 1)) +
        f a * (∮ w in C(c, R), ((w - a) ^ (n + 2))⁻¹) := by
      rw [circleIntegral.integral_add hi₁ hi₂]
      congr 1
      simp only [div_eq_mul_inv, circleIntegral.integral_const_mul]
    _ = _ := by rw [hzero, mul_zero, add_zero]

/-- Higher Cauchy formula at an arbitrary interior point, initially with division remainders. -/
theorem hermite_principal_part_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a c : ℂ) {R : ℝ} (ha : a ∈ ball c R) (n : ℕ) :
    (∮ w in C(c, R), f w / (w - a) ^ (n + 1)) =
      (2 * Real.pi * Complex.I : ℂ) * ((fun g : ℂ → ℂ => dslope g a)^[n] f) a := by
  induction n generalizing f with
  | zero =>
    simpa only [Nat.zero_add, pow_one, Function.iterate_zero_apply, smul_eq_mul,
      div_eq_inv_mul] using hf.diffContOnCl.circleIntegral_sub_inv_smul ha
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega]
    rw [hermite_principal_part_step hf a c (pos_of_mem_ball ha).le
      (fun w hw => sphere_disjoint_ball.ne_of_mem hw ha) n]
    rw [ih (hermite_dslope_differentiable hf a)]
    rw [Function.iterate_succ_apply]

/-- The principal-part value is the same on two circles enclosing the pole. -/
theorem hermite_principal_part_contour_independent {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (a c₁ c₂ : ℂ) {R₁ R₂ : ℝ}
    (ha₁ : a ∈ ball c₁ R₁) (ha₂ : a ∈ ball c₂ R₂) (n : ℕ) :
    (∮ w in C(c₁, R₁), f w / (w - a) ^ (n + 1)) =
      ∮ w in C(c₂, R₂), f w / (w - a) ^ (n + 1) := by
  rw [hermite_principal_part_dslope hf a c₁ ha₁ n,
    hermite_principal_part_dslope hf a c₂ ha₂ n]

/-- Complete higher Cauchy formula for an arbitrary interior pole. -/
theorem hermite_principal_part_derivative {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a c : ℂ) {R : ℝ} (ha : a ∈ ball c R) (n : ℕ) :
    (∮ w in C(c, R), f w / (w - a) ^ (n + 1)) =
      (2 * Real.pi * Complex.I / n.factorial : ℂ) * iteratedDeriv n f a := by
  calc
    (∮ w in C(c, R), f w / (w - a) ^ (n + 1)) =
        ∮ w in C(a, 1), f w / (w - a) ^ (n + 1) :=
      hermite_principal_part_contour_independent hf a c a ha
        (show a ∈ ball a (1 : ℝ) by simp) n
    _ = _ := by
      have hd : DiffContOnCl ℂ f (ball a (1 : ℝ)) := hf.diffContOnCl
      simpa only [smul_eq_mul, one_div, div_eq_inv_mul, mul_one] using
        hd.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1) n

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_dslope_differentiable
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_part_step
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_part_dslope
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_part_contour_independent
#print axioms LambertDigits.Transcendence.LinearForms.hermite_principal_part_derivative
