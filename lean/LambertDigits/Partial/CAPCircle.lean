import LambertDigits.Partial.CutCircle
import LambertDigits.NumberFields.Galois.ResonanceAllScaleCircleClosure

/-! The actual cut series and original
partially active series through every real scale. The finite Fourier
passage is adapted from the finite circle-law completion module;
its filter stays atTop throughout. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
open LambertDigits.NumberFields.Galois LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original partially
active series has its original circle laws from the common uniform
high-frequency input, with every other part of the transfer proved.
-/
theorem partialAllScaleLawOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    (r : ℕ) (hr : 1 ≤ r) : d.allScaleLaw r := by
  apply d.allScaleLaw_of_diagonalCut_allScaleLaws r hr
  intro n
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.diagonalCut
  apply cutAllScaleLawOfHighInput d hhigh _ _ _ _ r hr
  intro p hp
  exact (Nat.mem_primesLE.mp hp).2

/-- Paper: thm:res-partial (Theorem 3.19(ii)), conditional and
unrestricted natural word laws from the common uniform high-frequency
input, with the original series and sign convention.
-/
theorem partialNaturalWordLawsOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    (r : ℕ) (hr : 1 ≤ r) :
    d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  d.natural_word_laws_from_all_scale_circle_limit hr
    (partialAllScaleLawOfHighInput d hhigh r hr)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original partially
active series has its original circle laws on every real scale for
nonhalf activity. The original upper U-collision assertion is separate.
-/
theorem partialAllScaleLaw
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    (r : ℕ) (hr : 1 ≤ r) : d.allScaleLaw r :=
  partialAllScaleLawOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf) r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)), both phase-conditioned
and unrestricted natural word laws of the original partially active
series, including its original sign convention.
-/
theorem partialNaturalWordLaws
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    (r : ℕ) (hr : 1 ≤ r) :
    d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  d.natural_word_laws_from_all_scale_circle_limit hr
    (partialAllScaleLaw d hAS hhalf r hr)

end LambertDigits.Partial

#print axioms LambertDigits.Partial.partialAllScaleLawOfHighInput
#print axioms LambertDigits.Partial.partialNaturalWordLawsOfHighInput
#print axioms LambertDigits.Partial.partialAllScaleLaw
#print axioms LambertDigits.Partial.partialNaturalWordLaws
