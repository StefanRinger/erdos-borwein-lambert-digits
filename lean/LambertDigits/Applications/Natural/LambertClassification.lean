import LambertDigits.Applications.Natural.LambertSeries
import LambertDigits.Applications.Natural.DivisorCoefficients
import LambertDigits.Applications.Classical.QLogNormalization

/-! # The complete signed q-logarithm dichotomy of Corollary
-/
noncomputable section
namespace LambertDigits.Applications.Natural
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary LambertDigits.Applications.Classical

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), the positive q branch. -/
theorem plusLambertPositiveNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (plusLambertValueAt (B : ℝ)) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rw [← seriesValue_plusLambertCoeff hB]
  exact LambertDigits.Resonance.Natural.allActivePhaseDiagram_from_AS hAS
    (c := 2) (t := 1) (by decide) (by decide) two_isPrimitiveBase hB
    (by simpa only [pow_one] using qLogPlus_isMAllActive)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), q=-B with H_2(0)=-1. -/
theorem plusLambertNegativeNormalIff (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (plusLambertValueAt (-(B : ℝ))) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rw [← seriesValue_qLogMinusCoeff hB]
  exact LambertDigits.Resonance.Natural.allActivePhaseDiagram_from_AS hAS
    (c := 2) (t := 1) (by decide) (by decide) two_isPrimitiveBase hB
    (by simpa only [pow_one] using qLogMinus_isMAllActive)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), the literal plus sum at either sign. -/
theorem signedPlusLambertClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (plusLambertValueAt q) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  rcases hq with rfl | rfl
  · exact plusLambertPositiveNormalIff hAS hB
  · exact plusLambertNegativeNormalIff hAS hB

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), the paper's original alternating sum. -/
theorem qLogClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogTwo q) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r := by
  have hqabs : 2 ≤ |q| := by
    rcases hq with rfl | rfl
    · rw [abs_of_nonneg (Nat.cast_nonneg B)]
      exact_mod_cast hB
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg B)]
      exact_mod_cast hB
  rw [qLogTwo_eq_plusLambertValueAt hqabs]
  exact signedPlusLambertClassification hAS B hB q hq

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), both literal normalizations. -/
theorem signedQLogClassification (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (B : ℕ) (hB : 2 ≤ B) (q : ℝ) (hq : q = (B : ℝ) ∨ q = -(B : ℝ)) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (qLogTwo q) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) ∧
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (plusLambertValueAt q) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) :=
  ⟨qLogClassification hAS B hB q hq, signedPlusLambertClassification hAS B hB q hq⟩

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.plusLambertPositiveNormalIff
#print axioms LambertDigits.Applications.Natural.plusLambertNegativeNormalIff
#print axioms LambertDigits.Applications.Natural.signedPlusLambertClassification
#print axioms LambertDigits.Applications.Natural.qLogClassification
#print axioms LambertDigits.Applications.Natural.signedQLogClassification
