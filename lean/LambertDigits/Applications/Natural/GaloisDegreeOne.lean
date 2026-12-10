import LambertDigits.Applications.Natural.GaloisDegreeOneLaws
import LambertDigits.Certificates.E2FineClosure

/-! # The complete degree-one law with its sharp numerical enclosure -/

noncomputable section
open Filter
open scoped Topology NumberField
universe u

namespace LambertDigits.Applications.Natural
open LambertDigits.Applications.Classical

variable {K : Type u} [Field K] [NumberField K]

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), certified
zero-digit enclosure transferred without any numerical assumption.
-/
theorem galoisDegreeOneZeroFrequency (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hdegree : Module.finrank ℚ K = 1) :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (idealLambertValue K 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) := by
  rw [idealLambertValue_degree_one_two_eq hdegree]
  refine ⟨?_, LambertDigits.Certificates.erdosBorwein_zero_probability_interval⟩
  simpa [LambertDigits.Certificates.pZeroErdosBorwein, LambertDigits.Digits.Laws.binaryWordInterval] using
    (LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat hAS 1 0 (by decide)).1

/-- Paper: cor:galois-binary-degree-one (Corollary G.2), complete
degree-one statement with the field identification, natural word laws,
and the numerical enclosure. No Galois hypothesis is needed in degree one.
-/
theorem galoisDegreeOne (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hdegree : Module.finrank ℚ K = 1) :
    Nonempty (K ≃+* ℚ) ∧
    idealLambertValue K 2 = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (idealLambertValue K 2) ∧
    (Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (idealLambertValue K 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
      (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ∀ R v : ℕ, v < 2 ^ R → ∃ p : ℝ, 0 < p ∧
      Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (idealLambertValue K 2) v)
        atTop (𝓝 p) :=
  ⟨degreeOneRationalEquivalence hdegree,
    idealLambertValue_degree_one_two_eq hdegree,
    galoisDegreeOneNotNormal hAS hdegree,
    galoisDegreeOneZeroFrequency hAS hdegree,
    galoisDegreeOnePositiveWordFrequency hAS hdegree⟩

end LambertDigits.Applications.Natural
