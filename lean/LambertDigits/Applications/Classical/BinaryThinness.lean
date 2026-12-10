import LambertDigits.Applications.Classical.ThinCriterion
import LambertDigits.Applications.Classical.BinaryMixing
import LambertDigits.Applications.Classical.CircleProductPositive

/-! # Thin irrationality from an actual binary scale model

Mixing and atomlessness are used as built theorems. In this generic
statement, only the concrete arithmetic scale convergence is not established by this declaration;
Theorem supplies it.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Applications.Classical

/-- The completed analytic core of Corollary for every suitable column law.
-/
theorem irrational_add_thin_of_binary_scale_law
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ)
    [NullSingletonClass (LambertDigits.Digits.Laws.binaryCircleLaw ρ)]
    {α : ℝ} {𝒴 : Set ℝ} [NeBot (atTop ⊓ 𝓟 𝒴)]
    (hscale : Tendsto (LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α)
      (atTop ⊓ 𝓟 𝒴)
      (𝓝 (LambertDigits.Digits.Laws.finiteCirclePush (LambertDigits.Digits.Laws.binaryCircleLaw ρ))))
    (c : ℕ → ℤ) (hc : IsThin c) : Irrational (α + lambertSeries 2 c) := by
  exact irrational_add_thin_of_scale_mixing hscale
    ⟨realPairIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ),
      realPairIntegral_pos _, binaryCircleLaw_shiftIntegral_tendsto ρ hρ⟩ c hc

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.irrational_add_thin_of_binary_scale_law
