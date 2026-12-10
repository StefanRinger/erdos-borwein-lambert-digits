import LambertDigits.Applications.Natural.MainBinary
import LambertDigits.BinarySimpleNormality

/-! # The binary main theorem with failure of simple normality

This is the complete form of `thm:main-binary` (Theorem A).
The frequency, atomlessness and numerical clauses are inherited from
the existing main theorem.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Classical BigOperators Topology

namespace LambertDigits

/-- `thm:main-binary` (Theorem A). Both binary Lambert series
fail simple normality and have positive natural word frequencies,
atomless limiting laws and the stated zero-digit certificates.
-/
theorem binary_word_frequencies_pos_not_simply_normal :
    (¬ isSimplyNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬ isSimplyNormal 2 LambertDigits.Digits.Laws.qTwo) ∧
    NullSingletonClass (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec) ∧
    NullSingletonClass LambertDigits.Digits.Laws.unmarkedCircleLaw ∧
    (∀ R v : ℕ, v < 2 ^ R →
      (0 < (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
            (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
            (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R))))) ∧
      (0 < LambertDigits.Digits.Laws.unmarkedCircleLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R LambertDigits.Digits.Laws.qTwo v) atTop
          (𝓝 (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R LambertDigits.Digits.Laws.qTwo v) atTop
          (𝓝 (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))))) ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
      LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) := by
  exact ⟨LambertDigits.Binary.SimpleNormality.erdosBorwein_two_not_simply_normal,
    LambertDigits.Binary.SimpleNormality.primeFactor_two_not_simply_normal,
    (LambertDigits.Applications.Natural.mainBinary LambertDigits.Distribution.theoremAS_fullyActive).2.2⟩

end LambertDigits

#print axioms LambertDigits.binary_word_frequencies_pos_not_simply_normal
