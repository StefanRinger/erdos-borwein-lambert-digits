import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Certificates.E2FineClosure
import LambertDigits.Certificates.Q2Closure

/-! Certified natural zero-digit frequencies, with the exact intervals of.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Applications.Natural

/-- Paper: prop:zero-digit-certificates (Proposition D.1), E(2), with natural density. -/
theorem erdosBorweinZeroDigitCertificate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
    LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) := by
  refine ⟨?_, LambertDigits.Certificates.erdosBorwein_zero_probability_interval⟩
  simpa [LambertDigits.Certificates.pZeroErdosBorwein, LambertDigits.Digits.Laws.binaryWordInterval] using
    (LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat hAS 1 0 (by decide)).1

/-- Paper: prop:zero-digit-certificates (Proposition D.1), Q₂, with natural density. -/
theorem qTwoZeroDigitCertificate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 LambertDigits.Digits.Laws.qTwo 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroQTwo) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) := by
  refine ⟨?_, LambertDigits.Certificates.qTwo_zero_probability_interval⟩
  simpa [LambertDigits.Certificates.pZeroQTwo, LambertDigits.Digits.Laws.binaryWordInterval] using
    (LambertDigits.Correlation.Natural.qTwo_word_law_nat hAS 1 0 (by decide)).1

/-- Paper: prop:zero-digit-certificates (Proposition D.1), the literal two numerical enclosures. -/
theorem zeroDigitProbabilityCertificates :
    ((50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
      LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) ∧
    (1 / 2 : ℝ) < LambertDigits.Certificates.pZeroErdosBorwein := by
  refine ⟨LambertDigits.Certificates.erdosBorwein_zero_probability_interval,
    LambertDigits.Certificates.qTwo_zero_probability_interval, ?_⟩
  have h := LambertDigits.Certificates.erdosBorwein_zero_probability_interval.1
  norm_num at h ⊢
  linarith

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.erdosBorweinZeroDigitCertificate

#print axioms LambertDigits.Applications.Natural.qTwoZeroDigitCertificate

#print axioms LambertDigits.Applications.Natural.zeroDigitProbabilityCertificates
