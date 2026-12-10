import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalDynamicLabels
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalLowLabels
import LambertDigits.NumberFields.Binary.Law.OriginalModelReplacement

/-! # Doubled width: Exact connection from the original Fourier low term to its model -/
noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law.Doubled
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual
residue-arc low contribution is the literal-label rational kernel sum.
-/
theorem originalLowEqRationalKernelSum (r R γ : ℕ) (X u : ℝ) :
    originalArcLowContribution d r R γ X u =
      originalRationalKernelSum d r 0 X u (Icc 1 (H X))
        (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ)) := by
  simpa only [originalRationalKernelSum, Int.cast_zero, add_zero] using
    originalArcLowContributionEqRealKernelMeans d r R γ X u

/-- the recorded
model uses the actual active mean and the exact original rational slope.
-/
theorem originalRecordedModelEq (r R γ P k : ℕ) (X u : ℝ) (S : Finset ℕ) :
    rationalModelKernelSum d r 0 X u S
        (labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ)) =
      originalLabelModelSum d r R γ P k (d.middleMean X u)
        (doubleWidth X) u S := by
  simp only [rationalModelKernelSum, originalLabelModelSum, originalLabelSourceMean,
    originalLabelWeight, Int.cast_zero, add_zero] <;> rfl

/-- the actual original
Fourier low term reaches its dynamic recorded active model, uniformly
over the literal real source scales.
-/
theorem originalDynamicLowModelUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖originalArcLowContribution d r R γ X u -
        originalLabelModelSum d r R γ (P X) (2 * P X)
          (d.middleMean X u) (doubleWidth X) u (Icc 1 (H X))‖ ≤ ε := by
  filter_upwards [originalDynamicLabelModelUniform d hr R γ ε hε] with X hX
  intro u hu
  simpa only [← originalLowEqRationalKernelSum, originalRecordedModelEq] using hX u hu

end LambertDigits.NumberFields.Binary.Law.Doubled
