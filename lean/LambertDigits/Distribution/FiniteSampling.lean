import LambertDigits.Foundations.Analytic.PaperFiniteSampling

/-! Closed assembly of literal finite sampling at every integer origin. -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: as:sampling, all three literal finite sampling
bounds with a common absolute interval exponent before coefficient
mass and integer origins. Source declaration:
`LambertDigits.Foundations.Analytic.literalFiniteSampling`.
-/
theorem finiteSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ C : ℝ, 0 ≤ C →
      ∀ᶠ L : ℝ in atTop, LambertDigits.Foundations.Analytic.LiteralFiniteSamplingBounds A C L :=
  LambertDigits.Foundations.Analytic.literalFiniteSampling

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.finiteSampling
