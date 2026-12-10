import LambertDigits.Applications.Extensions.D4PureData
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle

/-! The unchanged complete circle laws and their genuine
Fourier coefficients, with nonvanishing before every logarithm. -/

noncomputable section
open MeasureTheory LambertDigits.Binary
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the original
complete circle law after all carries, for base two and source period two. -/
def d4Circle (ψ : ℕ) : Measure UnitAddCircle :=
  proxyCircleMeasure (c := 2) (r := 1) (t := 2) d4Data ψ

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual
Fourier coefficient of the complete original law, at an integer frequency. -/
def d4Fourier (ψ : ℕ) (k : ℤ) : ℂ := LambertDigits.Digits.Laws.circleFourier (d4Circle ψ) k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
Fourier coefficient is nonzero before its norm logarithm is taken. -/
theorem d4FourierNonzero (ψ : ℕ) (k : ℤ) : d4Fourier ψ k ≠ 0 :=
  proxyCircleMeasure_fourier_ne_zero (c := 2) (r := 1) (t := 2)
    d4Data (by norm_num) (by norm_num) (by norm_num) ψ k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the complete
original law equals the actual pure Poisson circle law. -/
theorem d4CircleEqPoisson (ψ : ℕ) :
    d4Circle ψ = poissonCircleLaw (pureRate (r := 1) d4PureData ψ) (pureJump 2 1) := by
  rw [d4Circle, d4PureCircleAgreement, pureCircleMeasure_eq_poissonCircleLaw]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the original
complete circle law is a probability measure. -/
instance d4CircleIsProbability (ψ : ℕ) : IsProbabilityMeasure (d4Circle ψ) := by
  unfold d4Circle
  infer_instance

end LambertDigits.Applications.Extensions
