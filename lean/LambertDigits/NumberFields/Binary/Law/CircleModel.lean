import LambertDigits.NumberFields.Binary.Law.ResonanceCompletion
import LambertDigits.Binary.PureModel
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle

noncomputable section
open MeasureTheory
open scoped Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem circleMeasure_eq_proxy {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) :
    d.circleMeasure r ψ =
      LambertDigits.Binary.proxyCircleMeasure (r := r) d.fullyActiveFactors ψ := by
  rw [d.circle_measure_eq_fully_active]
  exact (LambertDigits.Binary.proxyCircleMeasure_eq_pureCircleMeasure
    d.fullyActiveData d.two_le_c hr d.one_le_t ψ).symm

/-- probability, atomlessness, and the first Fourier coefficient
of the actual partially active model require no correlation import.
-/
theorem circleModelProperties {r : ℕ} (hr : 1 ≤ r) :
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t →
      IsProbabilityMeasure (d.circleMeasure r ψ) ∧
      NullSingletonClass (d.circleMeasure r ψ) ∧
      LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) 1 ≠ 0 := by
  have hm := LambertDigits.Binary.generalModelProperties_proved
    d.fullyActiveFactors d.two_le_c hr d.one_le_t
  intro ψ hψ
  rw [d.circleMeasure_eq_proxy hr ψ]
  exact ⟨(hm ψ hψ).1, (hm ψ hψ).2.1,
    LambertDigits.Binary.generalModel_first_fourier_ne_zero hm hψ⟩

#print axioms circleMeasure_eq_proxy
#print axioms circleModelProperties
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
