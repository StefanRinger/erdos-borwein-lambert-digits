import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Certificates.E2Closure

/-!
# Binary nonnormality from the natural word law

This small adapter uses the existing natural prefix law and the closed
zero-cylinder certificate. It does not import the original aggregate theorem-A
module or its unrelated conclusion hypotheses.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Applications.Natural

/-- Paper: thm:main-binary (Theorem A), the binary Lambert series is not
normal, directly from its actual natural word frequency. -/
theorem erdosBorweinNotNormalFromNaturalWordLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) := by
  intro hn
  have hlaw := LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat_range hAS 1 0 (by decide)
  have hnormal := hn 1 0 (by decide)
  have heq := tendsto_nhds_unique hlaw hnormal
  have hz : LambertDigits.Certificates.pZeroErdosBorwein = (1 / 2 : ℝ) := by
    simpa [LambertDigits.Certificates.pZeroErdosBorwein, LambertDigits.Digits.Laws.binaryWordInterval] using heq
  have hlo := LambertDigits.Certificates.erdosBorwein_zero_probability_gt_half
  rw [hz] at hlo
  exact (lt_irrefl _ hlo)

end LambertDigits.Applications.Natural
