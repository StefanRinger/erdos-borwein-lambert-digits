import LambertDigits.Foundations.Analytic.OriginalSignedFourier

/-! the full signed Fourier boundary at every real inner scale.
-/

noncomputable section
open Filter Finset Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Partial
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5), the two-sided original
Fourier sum differs from twice the actual unordered collision by the
original far-pair mean and the explicit H squared / u endpoint term. -/
theorem originalSignedFourierBoundaryBound (r R γ : ℕ) {X u : ℝ}
    (hu : 0 < u) (hH : H X ≤ ⌊u⌋₊) :
    ‖(∑ b ∈ nonzeroSignedGaps (H X),
      ∫ θ, originalSignedPairPhaseMean d r R γ b u θ ∂frequencyMass) -
      ((2 * d.collision r R γ u : ℝ) : ℂ)‖ ≤
      2 * originalFarMean d r X u + 3 * ((H X : ℝ)^2 / u) := by
  have hreflection : |originalSymmetricCountMean d r R γ (H X) u -
      2 * (originalArcFullContribution d r R γ X u).re| ≤ (H X : ℝ)^2 / u := by
    rw [originalArcFullContributionReal]
    exact originalSymmetricCountReflectionBoundary d r R γ hu hH
  have hpositive : |(originalArcFullContribution d r R γ X u).re -
      d.collision r R γ u| ≤ originalFarMean d r X u + (H X : ℝ)^2 / u := by
    have hreal := Complex.abs_re_le_norm
      (originalArcFullContribution d r R γ X u - (d.collision r R γ u : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hreal
    exact hreal.trans (originalFourierBoundaryBound d r R γ hu)
  rw [originalSignedFourierEqCount, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |originalSymmetricCountMean d r R γ (H X) u -
        2 * (originalArcFullContribution d r R γ X u).re| +
        |2 * (originalArcFullContribution d r R γ X u).re -
          2 * d.collision r R γ u| := abs_sub_le _ _ _
    _ = |originalSymmetricCountMean d r R γ (H X) u -
        2 * (originalArcFullContribution d r R γ X u).re| +
        2 * |(originalArcFullContribution d r R γ X u).re -
          d.collision r R γ u| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by linarith

/-- Paper: eq:res-pair-fourier (Equation C.5), all literal shifted
sources in both gap directions are positive at every allowed real inner scale. -/
theorem originalSignedSourcesPositiveUniform :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b ∈ nonzeroSignedGaps (H X), ∀ n ∈ LambertDigits.Arithmetic.Model.sample u,
        0 < (n : ℤ) + b := by
  filter_upwards [eventually_H_le_sqrt, eventually_ge_atTop (1 : ℝ)] with X hH hX
  intro u hu b hb n hn
  have hu0 : 0 ≤ u := (sqrt_nonneg X).trans hu.1
  have hfloor : H X ≤ ⌊u⌋₊ := (Nat.le_floor_iff hu0).mpr (hH.trans hu.1)
  have hnlow : ⌊u⌋₊ < n := (mem_Ioc.mp hn).1
  have hAbs : |b| ≤ (H X : ℤ) := by
    simpa only [Int.natCast_natAbs] using
      (show (b.natAbs : ℤ) ≤ (H X : ℤ) from
        by exact_mod_cast (memNonzeroSignedGaps.mp hb).2)
  have hbLower : -(H X : ℤ) ≤ b := (abs_le.mp hAbs).1
  omega

/-- Paper: eq:res-pair-fourier (Equation C.5), the displayed two-sided
original Fourier identity with an error tending to zero uniformly in
every real sqrt(X)≤u≤X. The actual original marks and exponent are retained. -/
theorem originalSignedFourierBoundaryUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖(∑ b ∈ nonzeroSignedGaps (H X),
        ∫ θ, originalSignedPairPhaseMean d r R γ b u θ ∂frequencyMass) -
        ((2 * d.collision r R γ u : ℝ) : ℂ)‖ ≤ ε := by
  filter_upwards [originalFarMeanUniform d hr (ε/4) (by linarith),
    H_sq_div_sqrt_tendsto.eventually
      (ge_mem_nhds (show (0 : ℝ) < ε/6 by linarith)),
    eventually_H_le_sqrt, eventually_ge_atTop (1 : ℝ)] with X hfar hend hH hX
  intro u hu
  have hsqrt : 0 < sqrt X :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)
  have hup : 0 < u := hsqrt.trans_le hu.1
  have hfloor : H X ≤ ⌊u⌋₊ := (Nat.le_floor_iff hup.le).mpr (hH.trans hu.1)
  have hboundary : (H X : ℝ)^2 / u ≤ (H X : ℝ)^2 / sqrt X :=
    div_le_div_of_nonneg_left (sq_nonneg _) hsqrt hu.1
  exact (originalSignedFourierBoundaryBound d r R γ hup hfloor).trans
    (by linarith [hfar u hu])

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.originalSignedFourierBoundaryBound
#print axioms LambertDigits.Foundations.Analytic.originalSignedSourcesPositiveUniform
#print axioms LambertDigits.Foundations.Analytic.originalSignedFourierBoundaryUniform
