import LambertDigits.Applications.Natural.ZeroDigits
import LambertDigits.Applications.Natural.PisotBinaryLaw

/-! # The complete binary main theorem, with natural density on all scales -/
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Applications.Natural
open LambertDigits.Digits.Laws

/-- Paper: thm:main-binary (Main Theorem), the unmarked companion is
nonnormal directly from its actual prefix digit law.
-/
theorem qTwoNotNormalFromNaturalWordLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo := by
  intro hn
  have hlaw := LambertDigits.Correlation.Natural.qTwo_word_law_nat_range hAS 1 0 (by decide)
  have heq := tendsto_nhds_unique hlaw (hn 1 0 (by decide))
  have hz : LambertDigits.Certificates.pZeroQTwo = (1 / 2 : ℝ) := by
    simpa [LambertDigits.Certificates.pZeroQTwo, binaryWordInterval] using heq
  have hlo := LambertDigits.Certificates.qTwo_zero_probability_interval.1
  rw [hz] at hlo
  norm_num at hlo

/-- Paper: thm:main-binary (Main Theorem), every assertion of the
final text for both the compound-Poisson and the unmarked Poisson law.
The two frequency filters range through every real prefix or dyadic scale.
-/
theorem mainBinary (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo) ∧
    NullSingletonClass (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec) ∧
    NullSingletonClass unmarkedCircleLaw ∧
    (∀ R v : ℕ, v < 2 ^ R →
      (0 < (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
          (binaryWordInterval R v) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
            (binaryWordInterval R v))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
            (binaryWordInterval R v)))) ∧
      (0 < unmarkedCircleLaw.real (binaryWordInterval R v) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R qTwo v) atTop
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R qTwo v) atTop
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))))) ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
      LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) := by
  refine ⟨erdosBorweinNotNormalFromNaturalWordLaw hAS,
    qTwoNotNormalFromNaturalWordLaw hAS, inferInstance, inferInstance, ?_,
    LambertDigits.Certificates.erdosBorwein_zero_probability_interval, LambertDigits.Certificates.qTwo_zero_probability_interval⟩
  intro R v hv
  have hE := LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat hAS R v hv
  have hQ := LambertDigits.Correlation.Natural.qTwo_word_law_nat hAS R v hv
  have hp := pow_pos binaryParityLower_pos R
  exact ⟨⟨hp.trans_le hE.2.1, hE.1,
      (LambertDigits.Correlation.Natural.erdos_borwein_scales_word_laws_nat hAS R v).1⟩,
    ⟨hp.trans_le hQ.2.1, hQ.1, (LambertDigits.Correlation.Natural.q_two_scales_word_laws_nat hAS R v).1⟩⟩

end LambertDigits.Applications.Natural
#print axioms LambertDigits.Applications.Natural.qTwoNotNormalFromNaturalWordLaw
#print axioms LambertDigits.Applications.Natural.mainBinary
