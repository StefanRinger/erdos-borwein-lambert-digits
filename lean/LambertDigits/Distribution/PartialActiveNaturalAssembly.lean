import LambertDigits.Partial.CAPCircle
import LambertDigits.Partial.ModelConsequences
import LambertDigits.Distribution.PartiallyActive

/-! Closed natural partially active laws.
The original marked collision upper statement is deliberately a separate
unresolved Paper clause. This file closes only the actual natural circle
and word conclusions once CAPCircle has been checked. -/

noncomputable section
namespace LambertDigits.Distribution

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original all-scale
circle laws for nonhalf partially active pure data.
-/
theorem partialActiveCircle {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    d.allScaleLaw r :=
  LambertDigits.Partial.partialAllScaleLaw d theoremASPartialUniform hhalf r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original conditional
and unrestricted natural word laws for nonhalf partially active data.
-/
theorem partialActiveNaturalWords {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  LambertDigits.Partial.partialNaturalWordLaws d theoremASPartialUniform hhalf r hr

/-- Paper: thm:res-partial (Theorem 3.19(ii)), nonnormality of the
original partially active arithmetic series for nonhalf activity.
-/
theorem partialActiveNotNormal {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) :=
  LambertDigits.Partial.notNormalOfAllScaleLaw d hr (partialActiveCircle d hhalf r hr)

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.partialActiveCircle
#print axioms LambertDigits.Distribution.partialActiveNaturalWords

#print axioms LambertDigits.Distribution.partialActiveNotNormal
