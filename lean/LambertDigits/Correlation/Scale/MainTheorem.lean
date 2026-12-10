import LambertDigits.Correlation.Scale.Laws
import LambertDigits.Correlation.Scale.MainTheoremLowerContract

noncomputable section
open Filter MeasureTheory LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Topology

namespace LambertDigits.Correlation.Scale

/-- Theorem including both numerical intervals, with H* as the sole input.
-/
theorem theorem_a_from_h_star (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 LambertDigits.Digits.Laws.qTwo) ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (LambertDigits.Digits.Laws.logWordFrequencyReal 2 R
          (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
        (𝓝 ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      0 < (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
        (LambertDigits.Digits.Laws.binaryWordInterval R v)) ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (LambertDigits.Digits.Laws.logWordFrequencyReal 2 R LambertDigits.Digits.Laws.qTwo v) atTop
        (𝓝 (LambertDigits.Digits.Laws.unmarkedCircleLaw.real
          (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      0 < LambertDigits.Digits.Laws.unmarkedCircleLaw.real
        (LambertDigits.Digits.Laws.binaryWordInterval R v)) ∧
    NullSingletonClass (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
      LambertDigits.Digits.Laws.elementaryMarkDensity_spec) ∧
    NullSingletonClass LambertDigits.Digits.Laws.unmarkedCircleLaw ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
      pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ pZeroQTwo ∧
      pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) :=
  theorem_a_from_collision_from_log (collision_from_h_star hH)

#check @theorem_a_from_h_star
#print axioms theorem_a_from_h_star
end LambertDigits.Correlation.Scale
