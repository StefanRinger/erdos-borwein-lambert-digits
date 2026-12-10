import LambertDigits.Applications.Natural.BaileyOrdinary
import LambertDigits.Applications.Natural.ZeroDigits
import LambertDigits.Digits.Laws.UniformDistribution

/-! # The complete ordinary Bailey--Crandall corollary from the closed AS input -/

noncomputable section
open Finset Filter MeasureTheory
open LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Classical Topology

namespace LambertDigits.Applications.Natural

/-- Paper: cor:bailey-crandall (Corollary 3.18), the complete ordinary law,
the literal interval, and the unchanged certified enclosure for p_0.
-/
theorem baileyCrandallCorollary (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (¬ IsEquidistributedModOne baileyCrandall) ∧
    Tendsto (sequenceNaturalCircleEmpiricalReal baileyCrandall) atTop
      (𝓝 baileyCrandallCircleLaw) ∧
    Tendsto baileyNaturalIntervalFrequency atTop (𝓝 pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
    pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) :=
  ⟨baileyNotEquidistributed hAS, baileyNaturalCircleLimit hAS,
    baileyNaturalIntervalLimit hAS, zeroDigitProbabilityCertificates.1⟩

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.baileyCrandallCorollary
