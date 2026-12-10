import LambertDigits.Foundations.Analytic.MergedMeanConvergence
import LambertDigits.Foundations.Analytic.MergedCanonicalField

/-! the full intensity limit for the original canonical merged field.
The original field construction is shared with the corresponding statement in MergedCanonicalField.
The literal mean endpoint combines its proved eventual actualness with
MergedMeanConvergence, without an additional probabilistic assumption.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-mean (Equation B.49), the full delta limit for
the canonical actual merged field on the unchanged real source. No source
coupling, good-class, or intensity assumption remains in this endpoint. -/
theorem canonicalMergedMeanTendsto (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (canonicalMergedField d r C Y η).b) l
      (𝓝 d.supportDensity) :=
  actualMergedMeanTendsto d r C hr hC htC hη hηhalf hl
    (fun Y => canonicalMergedField d r C Y η)
    ((canonicalMergedFieldEventuallyActual d r C η).filter_mono hl)

/-- Paper: eq:arith-merged-mean (Equation B.49), everywhere nonzero
coefficients give canonical merged intensity one, with all original scales. -/
theorem canonicalMergedMeanFullSupport (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    (hsupport : ∀ n : ℕ, 0 < n → d.factors.coeff n ≠ 0) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (canonicalMergedField d r C Y η).b) l (𝓝 1) := by
  have hδ : d.supportDensity = 1 :=
    LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero hsupport
  simpa only [hδ] using canonicalMergedMeanTendsto d r C hr hC htC hη hηhalf hl

#print axioms canonicalMergedMeanTendsto
#print axioms canonicalMergedMeanFullSupport
end LambertDigits.Foundations.Analytic
