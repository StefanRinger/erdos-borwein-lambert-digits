import LambertDigits.Probability.EntropyMixture
import LambertDigits.Probability.WindowMass

/-! Complex finite expectations commute with a measurable initial average. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset
namespace LambertDigits.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]

/-- Every complex fiber expectation is integrable; finite tests are automatically bounded. -/
theorem fiber_expectation_c_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : Ω → Law α) (hp : ∀ a, Measurable (fun s => (p s).mass a))
    (f : α → ℂ) : Integrable (fun s => expectationC (p s).mass f) μ := by
  unfold expectationC
  exact integrable_finsetSum _ (fun a _ =>
    (law_atom_integrable μ p hp a).ofReal.mul_const (f a))

/-- The exact mixture; the integral is over the original initial law. -/
theorem mixed_law_expectation_c (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Law α) (hp : ∀ a, Measurable (fun s => (p s).mass a))
    (f : α → ℂ) :
    expectationC (mixedLaw μ p hp).mass f =
      ∫ s, expectationC (p s).mass f ∂μ := by
  unfold expectationC
  calc
    _ = ∑ a, ∫ s, ((p s).mass a : ℂ) * f a ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_mul_const, integral_complex_ofReal]
      rfl
    _ = _ := (integral_finsetSum univ (fun a _ =>
      (law_atom_integrable μ p hp a).ofReal.mul_const (f a))).symm

#print axioms fiber_expectation_c_integrable
#print axioms mixed_law_expectation_c
end LambertDigits.Probability
