import LambertDigits.NumberFields.Binary.Law.ComplexFixedModel

/-! # Replacing bounded complex models after absolute kernel summation

Case II. The per-gap mark error is paid once
against the total kernel mass, never against the number of source gaps.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law
open WeightedPoisson
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem complexModelReplacementBound :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : ℕ → ℂ,
      ∀ μ : Fin (d.factors.maxMultiplier + 1) → ℝ, ∀ L u ε : ℝ,
      (∀ i, 0 ≤ μ i) → 1 ≤ L → 0 ≤ ε → ∀ S : Finset ℕ,
      (∀ b ∈ S, ‖sourcesMean u (complexPairTest f b) -
        sourcesMean u (complexPairTest g b)‖ ≤ ε) →
        ‖complexLabelModelSum d f μ L u S - complexLabelModelSum d g μ L u S‖ ≤ ε * C := by
  obtain ⟨C, hC, hweights⟩ := rationalNaturalWeightedError
  refine ⟨C, hC, ?_⟩
  intro f g μ L u ε hμ hL hε S hdifference
  have h := hweights _ Fin.val μ hμ 1 1 (by decide) (by decide) L hL S
    (fun b => sourcesMean u (complexPairTest f b))
    (fun b => sourcesMean u (complexPairTest g b)) ε hε hdifference
  simpa only [complexLabelModelSum, Nat.cast_one, one_mul, div_one] using h

end LambertDigits.NumberFields.Binary.Law
