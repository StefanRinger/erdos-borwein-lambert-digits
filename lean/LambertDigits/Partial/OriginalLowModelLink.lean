import LambertDigits.Partial.OriginalDynamicLabels
import LambertDigits.Partial.OriginalLowLabels
import LambertDigits.Partial.OriginalModelReplacement

/-! # Exact connection from the original Fourier low term to its model -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
residue-arc low contribution is the literal-label rational kernel sum. -/
theorem originalLowEqRationalKernelSum (r R γ : ℕ) (X u : ℝ) :
    originalArcLowContribution d r R γ X u =
      originalRationalKernelSum d r 0 X u (Icc 1 (H X))
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ)) := by
  simpa only [originalRationalKernelSum, Int.cast_zero, add_zero] using
    originalArcLowContributionEqRealKernelMeans d r R γ X u

/-- Paper: prop:res-collision-upper (Proposition 3.4), the recorded
model uses the actual active mean and the exact original rational slope. -/
theorem originalRecordedModelEq (r R γ P k : ℕ) (X u : ℝ) (S : Finset ℕ) :
    rationalModelKernelSum d r 0 X u S
        (labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ)) =
      originalLabelModelSum d r R γ P k (activeTwoMean d.factors.P₀ X u)
        (L₀ X) u S := by
  simp only [rationalModelKernelSum, originalLabelModelSum, originalLabelSourceMean,
    originalLabelWeight, Int.cast_zero, add_zero] <;> rfl

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual original
Fourier low term reaches its dynamic recorded active model, uniformly
over the literal real source scales.
-/
theorem originalDynamicLowModelUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖originalArcLowContribution d r R γ X u -
        originalLabelModelSum d r R γ (P X) (2 * P X)
          (activeTwoMean d.factors.P₀ X u) (L₀ X) u (Icc 1 (H X))‖ ≤ ε := by
  filter_upwards [originalDynamicLabelModelUniform d hr R γ ε hε] with X hX
  intro u hu
  simpa only [← originalLowEqRationalKernelSum, originalRecordedModelEq] using hX u hu

end LambertDigits.Partial
