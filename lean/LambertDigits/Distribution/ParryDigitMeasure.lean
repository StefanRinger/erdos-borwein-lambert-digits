import LambertDigits.Foundations.Analytic.ParryDigitMeasure

noncomputable section
open MeasureTheory

namespace LambertDigits.Distribution

/-- Paper  lem:parrymarkov (Lemma A.13), image clause.
-/
theorem parryDigitMeasureProperties {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    IsProbabilityMeasure (LambertDigits.Foundations.Analytic.parryDigitMeasure β) ∧
      MeasurePreserving LambertDigits.Foundations.Analytic.greedyShift (LambertDigits.Foundations.Analytic.parryDigitMeasure β)
        (LambertDigits.Foundations.Analytic.parryDigitMeasure β) ∧
      Ergodic LambertDigits.Foundations.Analytic.greedyShift (LambertDigits.Foundations.Analytic.parryDigitMeasure β) ∧
      LambertDigits.Foundations.Analytic.parryDigitMeasure β (LambertDigits.Foundations.Analytic.greedyShiftSpace β) = 1 ∧
      IsClosed (LambertDigits.Foundations.Analytic.greedyShiftSpace β) ∧
      Set.MapsTo LambertDigits.Foundations.Analytic.greedyShift
        (LambertDigits.Foundations.Analytic.greedyShiftSpace β) (LambertDigits.Foundations.Analytic.greedyShiftSpace β) ∧
      ∀ ω ∈ LambertDigits.Foundations.Analytic.greedyShiftSpace β, ∀ n : ℕ, ω n ≤ ⌊β⌋₊ :=
  LambertDigits.Foundations.Analytic.parryDigitMeasureProperties hβ.1

end LambertDigits.Distribution
