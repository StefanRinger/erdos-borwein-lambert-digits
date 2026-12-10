import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Distribution.FullyActive
import LambertDigits.Certificates.E2Closure
import LambertDigits.Certificates.Q2Closure

/-! # Simple normality and the binary zero-digit limits

The natural word laws use the same positions as the simple-normality
definition. Their certified zero-digit limits therefore give the stronger
negative conclusions in  `thm:main-binary` (Theorem A).
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Binary.SimpleNormality

/-- `thm:main-binary` (Theorem A): a nonuniform natural zero-digit
limit excludes simple normality in base two.
-/
theorem not_simply_normal_of_binary_zero_word_limit
    {x probability : ℝ}
    (hzero : Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 1 x m = 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 probability))
    (hne : probability ≠ (1 / 2 : ℝ)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsSimplyNormal 2 x := by
  intro hn
  have hw : LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 1 x = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 x := by
    funext n
    simp [LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt]
  rw [hw] at hzero
  apply hne
  apply tendsto_nhds_unique hzero
  simpa only [Nat.cast_ofNat] using hn 0 (by decide)

/-- `thm:main-binary` (Theorem A): the Erdős--Borwein constant
is not simply normal in base two.
-/
theorem erdosBorwein_two_not_simply_normal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsSimplyNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) := by
  have hzero := LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat_range
    LambertDigits.Distribution.theoremAS_fullyActive 1 0 (by decide)
  apply not_simply_normal_of_binary_zero_word_limit
    (probability := LambertDigits.Certificates.pZeroErdosBorwein)
  · simpa [LambertDigits.Certificates.pZeroErdosBorwein, LambertDigits.Digits.Laws.binaryWordInterval] using hzero
  · exact ne_of_gt LambertDigits.Certificates.erdosBorwein_zero_probability_gt_half

/-- `thm:main-binary` (Theorem A): the prime-factor Lambert
companion is not simply normal in base two.
-/
theorem primeFactor_two_not_simply_normal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsSimplyNormal 2 LambertDigits.Digits.Laws.qTwo := by
  have hzero := LambertDigits.Correlation.Natural.qTwo_word_law_nat_range
    LambertDigits.Distribution.theoremAS_fullyActive 1 0 (by decide)
  apply not_simply_normal_of_binary_zero_word_limit
    (probability := LambertDigits.Certificates.pZeroQTwo)
  · simpa [LambertDigits.Certificates.pZeroQTwo, LambertDigits.Digits.Laws.binaryWordInterval] using hzero
  · intro heq
    have hlo := LambertDigits.Certificates.qTwo_zero_probability_interval.1
    rw [heq] at hlo
    norm_num at hlo

end LambertDigits.Binary.SimpleNormality

#print axioms LambertDigits.Binary.SimpleNormality.not_simply_normal_of_binary_zero_word_limit
#print axioms LambertDigits.Binary.SimpleNormality.erdosBorwein_two_not_simply_normal
#print axioms LambertDigits.Binary.SimpleNormality.primeFactor_two_not_simply_normal
