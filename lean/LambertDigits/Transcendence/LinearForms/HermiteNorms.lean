import LambertDigits.Transcendence.LinearForms.HermiteJetContour

/-! # Normalized contour estimates for the corrected Hermite formula

The general circle estimates contain no Baker hypothesis.
-/

noncomputable section

open scoped BigOperators
open Complex Polynomial Metric Set

namespace LambertDigits.Transcendence.LinearForms

/-- A uniform numerator bound and two denominator bounds control the normalized circle value. -/
theorem hermite_normalized_integral_bound (f g : ℂ → ℂ) (c z : ℂ)
    {R A B D : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 < D)
    (hf : ∀ w ∈ sphere c R, ‖f w‖ ≤ A)
    (hg : ∀ w ∈ sphere c R, B ≤ ‖g w‖)
    (hd : ∀ w ∈ sphere c R, D ≤ ‖w - z‖) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(c, R), f w / (g w * (w - z)))‖ ≤ R * A / (B * D) := by
  have hp : ∀ w ∈ sphere c R, ‖f w / (g w * (w - z))‖ ≤ A / (B * D) := by
    intro w hw
    rw [norm_div, norm_mul]
    exact div_le_div₀ hA (hf w hw) (mul_pos hB hD)
      (mul_le_mul (hg w hw) (hd w hw) hD.le (norm_nonneg _))
  simpa only [smul_eq_mul, mul_div_assoc] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hp

/-- The additional polynomial numerator factor contributes its norm bound multiplicatively. -/
theorem hermite_remainder_bound (Q : ℂ[X]) (f : ℂ → ℂ) (c z : ℂ)
    {R A B D N : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 < D)
    (hf : ∀ w ∈ sphere c R, ‖f w‖ ≤ A)
    (hQ : ∀ w ∈ sphere c R, B ≤ ‖Q.eval w‖)
    (hd : ∀ w ∈ sphere c R, D ≤ ‖w - z‖) (hz : ‖Q.eval z‖ ≤ N) :
    ‖Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(c, R), f w / (Q.eval w * (w - z)))‖ ≤ N * R * A / (B * D) := by
  rw [norm_mul]
  calc
    _ ≤ N * (R * A / (B * D)) := mul_le_mul hz
      (hermite_normalized_integral_bound f Q.eval c z hR hA hB hD hf hQ hd)
      (norm_nonneg _) ((norm_nonneg _).trans hz)
    _ = _ := by ring

/-- On a small contour with an exterior target point, the unweighted Cauchy term vanishes. -/
theorem hermite_local_kernel_formula (Q : ℂ[X]) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (c z : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∉ closedBall c r)
    (hQ : ∀ w ∈ sphere c r, Q.eval w ≠ 0) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(c, r), f w * hermiteDifferenceKernel Q w z / Q.eval w) =
      -Q.eval z * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(c, r), f w / (Q.eval w * (w - z))) := by
  have hne (w : ℂ) (hw : w ∈ sphere c r) : w - z ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem (sphere_subset_closedBall hw) hz)
  have hck : ContinuousOn (fun w => hermiteDifferenceKernel Q w z) (sphere c r) := by
    simpa only [hermiteSourceKernelPolynomial_eval] using
      (hermiteSourceKernelPolynomial Q z).differentiable.continuous.continuousOn
  have hi₁ : CircleIntegrable
      (fun w => f w * hermiteDifferenceKernel Q w z / Q.eval w) c r :=
    ((hf.continuous.continuousOn.mul hck).div
      Q.differentiable.continuous.continuousOn hQ).circleIntegrable hr
  have hi₂ : CircleIntegrable
      (fun w => Q.eval z * (f w / (Q.eval w * (w - z)))) c r :=
    (continuousOn_const.mul (hf.continuous.continuousOn.div
      (Q.differentiable.continuous.continuousOn.mul (by fun_prop))
      (fun w hw => mul_ne_zero (hQ w hw) (hne w hw)))).circleIntegrable hr
  have hsplit : (∮ w in C(c, r), f w / (w - z)) =
      (∮ w in C(c, r), f w * hermiteDifferenceKernel Q w z / Q.eval w) +
        Q.eval z * (∮ w in C(c, r), f w / (Q.eval w * (w - z))) := by
    calc
      _ = ∮ w in C(c, r), f w * hermiteDifferenceKernel Q w z / Q.eval w +
          Q.eval z * (f w / (Q.eval w * (w - z))) := by
        apply circleIntegral.integral_congr hr
        intro w hw
        exact hermite_kernel_decompose Q w z (f w) (hQ w hw) (hne w hw)
      _ = _ := by rw [circleIntegral.integral_add hi₁ hi₂, circleIntegral.integral_const_mul]
  have hzero : (∮ w in C(c, r), f w / (w - z)) = 0 := by
    simpa only [Nat.zero_add, pow_one] using hermite_principal_part_outside hf z c hr hz 0
  rw [hzero] at hsplit
  linear_combination -(2 * Real.pi * Complex.I : ℂ)⁻¹ * hsplit

/-- The pole-free kernel on a small contour has exactly the required remainder norm bound. -/
theorem hermite_local_kernel_bound (Q : ℂ[X]) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (c z : ℂ)
    {r A B D N : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 < D)
    (hz : z ∉ closedBall c r)
    (hfbound : ∀ w ∈ sphere c r, ‖f w‖ ≤ A)
    (hQ : ∀ w ∈ sphere c r, B ≤ ‖Q.eval w‖)
    (hd : ∀ w ∈ sphere c r, D ≤ ‖w - z‖) (hQz : ‖Q.eval z‖ ≤ N) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(c, r), f w * hermiteDifferenceKernel Q w z / Q.eval w)‖ ≤
      N * r * A / (B * D) := by
  have hQne : ∀ w ∈ sphere c r, Q.eval w ≠ 0 := by
    intro w hw
    exact norm_ne_zero_iff.mp (ne_of_gt (hB.trans_le (hQ w hw)))
  rw [hermite_local_kernel_formula Q hf c z hr hz hQne, neg_mul, norm_neg]
  exact hermite_remainder_bound Q f c z hr hA hB hD hfbound hQ hd hQz

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_normalized_integral_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_remainder_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_local_kernel_formula
#print axioms LambertDigits.Transcendence.LinearForms.hermite_local_kernel_bound
