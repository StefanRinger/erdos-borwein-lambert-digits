import LambertDigits.Partial.OriginalSourceBoundary

/-! # Uniform original Fourier approximation at all real inner scales -/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the full positive-gap original arc count is real.
-/
theorem originalArcFullContributionRealCast (r R γ : ℕ) (X u : ℝ) :
    originalArcFullContribution d r R γ X u =
      ((originalArcFullContribution d r R γ X u).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [originalArcFullContributionEqCount]
    simp

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the reverse original Fourier bound retains the literal H squared / u endpoint.
-/
theorem originalFullContributionLeCollisionAndBoundary (r R γ : ℕ)
    (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (originalArcFullContribution d r R γ X u).re ≤
      d.collision r R γ u + (H X : ℝ) ^ 2 / u := by
  have hcard : (∑ b ∈ Icc 1 (H X),
      ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) ≤
      ((originalPairSet d r R γ (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) + (H X : ℝ) ^ 2 := by
    exact_mod_cast originalShortSourcesSumLePairs d r R γ ⌊u⌋₊ ⌊2 * u⌋₊ (H X)
  rw [originalArcFullContributionReal, LambertDigits.NumberFields.Galois.PartiallyActiveData.collision,
    originalCollisionCountEq]
  simpa only [add_div] using div_le_div_of_nonneg_right hcard hu

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the literal original collision differs from its positive-gap arc sum
by at most the actual far pairs and H squared / u.
-/
theorem originalFourierBoundaryBound (r R γ : ℕ)
    {X u : ℝ} (hu : 0 < u) :
    ‖originalArcFullContribution d r R γ X u - (d.collision r R γ u : ℂ)‖ ≤
      originalFarMean d r X u + (H X : ℝ) ^ 2 / u := by
  rw [originalArcFullContributionRealCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hright := originalFullContributionLeCollisionAndBoundary d r R γ X hu.le
  have hleft := originalCollisionShortFar d r R γ (H X) hu.le
  rw [← originalArcFullContributionReal d r R γ X u] at hleft
  change d.collision r R γ u ≤ (originalArcFullContribution d r R γ X u).re +
    originalFarMean d r X u at hleft
  have hfar : 0 ≤ originalFarMean d r X u := div_nonneg (Nat.cast_nonneg _) hu.le
  have hend : 0 ≤ (H X : ℝ) ^ 2 / u := div_nonneg (sq_nonneg _) hu.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
vanishing original Fourier error uniformly for every real source scale
between square root X and X. Positive gaps count unordered pairs once.
-/
theorem originalFourierBoundaryUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖originalArcFullContribution d r R γ X u - (d.collision r R γ u : ℂ)‖ ≤ ε := by
  filter_upwards [originalFarMeanUniform d hr (ε / 2) (by linarith),
    H_sq_div_sqrt_tendsto.eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
    eventually_ge_atTop (1 : ℝ)] with X hfar hend hX
  intro u hu
  have hsqrt : 0 < Real.sqrt X :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)
  have hup : 0 < u := hsqrt.trans_le hu.1
  have hboundary := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ)) hsqrt hu.1
  exact (originalFourierBoundaryBound d r R γ hup).trans (by linarith [hfar u hu])

end LambertDigits.Partial
