import LambertDigits.Additive.PowerGapCaps

/-! # The common nonlinear gap-cap failure has the genuine lambda^(-10) rate -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
finite-gap cap majorant is uniform over the inner source scale. -/
def gapCapPolynomialMajorant (A X : ℝ) : ℝ :=
  3*A*(lambda X)^2*(3/2 : ℝ)^(-(LambertDigits.Collision.w X : ℝ))*
    exp (10*log (lambda X)+momentError (3/2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
outer-prime Mertens estimate applies to any true finite gap set of the
required quadratic cardinality; no gap-by-gap source replacement occurs. -/
theorem gapCapFailureUniform (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u → ∀ B : Finset ℕ,
      (B.card : ℝ) ≤ A*(lambda X)^2 → (∀ b ∈ B, (b : ℝ) ≤ u) →
        gapCapFailure X u B ≤ gapCapPolynomialMajorant A X := by
  filter_upwards [outside_prime_sum_uniform,tendsto_sqrt_atTop.eventually_ge_atTop 1]
    with X hsum hsqrt
  intro u hu B hB hgap
  have hfree := gapCapFailureMomentLe (X := X) (hsqrt.trans hu) B hgap
    (z := (3/2 : ℝ)) (by norm_num) (by norm_num)
  have hExp : exp (((3/2 : ℝ)-1)*outsidePrimeSum X u+momentError (3/2)) ≤
      exp (10*log (lambda X)+momentError (3/2)) := by
    apply exp_le_exp.mpr
    have h := hsum u hu
    nlinarith
  calc
    _ ≤ 3*(B.card : ℝ)*(3/2 : ℝ)^(-(LambertDigits.Collision.w X : ℝ))*
        exp (((3/2 : ℝ)-1)*outsidePrimeSum X u+momentError (3/2)) := hfree
    _ ≤ 3*(B.card : ℝ)*(3/2 : ℝ)^(-(LambertDigits.Collision.w X : ℝ))*
        exp (10*log (lambda X)+momentError (3/2)) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ ≤ 3*(A*(lambda X)^2)*(3/2 : ℝ)^(-(LambertDigits.Collision.w X : ℝ))*
        exp (10*log (lambda X)+momentError (3/2)) := by gcongr
    _ = _ := by unfold gapCapPolynomialMajorant; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the already
proved exponential cap rate absorbs the actual quadratic number of tests
and ten additional powers of lambda. -/
theorem gapCapTenthMomentTendsto (A : ℝ) :
    Tendsto (fun X : ℝ => (lambda X)^10*gapCapPolynomialMajorant A X) atTop (𝓝 0) := by
  have h := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto
    (z := (3/2 : ℝ)) (by norm_num) 9 10).const_mul (3*A*exp (momentError (3/2)))
  norm_num only [show (9 : ℝ)+3=12 by norm_num,rpow_ofNat,mul_zero] at h
  apply h.congr
  intro X
  unfold gapCapPolynomialMajorant
  simp only [LambertDigits.Arithmetic.Model.PaperParameter.w, LambertDigits.Arithmetic.Model.PaperParameter.nu,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda, LambertDigits.Collision.w, LambertDigits.Collision.lambda]
  rw [exp_add]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
common source exception is at most lambda^(-10), uniformly for every
admissible finite gap set and every inner real source scale. -/
theorem gapCapFailurePowerTenEventually (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u → ∀ B : Finset ℕ,
      (B.card : ℝ) ≤ A*(lambda X)^2 → (∀ b ∈ B, (b : ℝ) ≤ u) →
        gapCapFailure X u B ≤ 1/(lambda X)^10 := by
  filter_upwards [gapCapFailureUniform A,
    (gapCapTenthMomentTendsto A).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    lambda_tendsto.eventually_gt_atTop 0] with X hbound hsmall hLambda
  intro u hu B hB hgap
  refine (hbound u hu B hB hgap).trans ?_
  apply (le_div_iff₀ (pow_pos hLambda 10)).mpr
  simpa only [mul_comm] using hsmall

end LambertDigits.Additive

#print axioms LambertDigits.Additive.gapCapFailurePowerTenEventually
