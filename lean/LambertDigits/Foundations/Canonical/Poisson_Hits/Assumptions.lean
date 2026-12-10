import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess
import LambertDigits.Probability.DilationBounds
import LambertDigits.Digits.Laws.Products

/-! The scale conclusions on a fixed prescribed set,
including the dilation conclusion.
-/

open Filter
open scoped Topology

namespace LambertDigits.Poisson.Hits
noncomputable section

/-- The unmarked conclusion on the explicitly prescribed set of scales. -/
def hitsMinusOn (𝒴 : Set ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
    Tendsto (LambertDigits.Digits.Laws.scaleMean (LambertDigits.Digits.Laws.testMinus R θ))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R θ))

/-- The marked conclusion on exactly the same set of scales. -/
def hitsTauOn (π : LambertDigits.Digits.Laws.MarkDensity) (𝒴 : Set ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ,
    Tendsto (LambertDigits.Digits.Laws.scaleMean (LambertDigits.Digits.Laws.testTau R θ))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (LambertDigits.Digits.Laws.poissonTau π R θ))

end
end LambertDigits.Poisson.Hits
