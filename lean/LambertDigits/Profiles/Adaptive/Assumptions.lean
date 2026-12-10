import LambertDigits.Profiles.Adaptive.Definitions

/-! # Analytic interfaces for the square-root profile window

These are named propositions, not axioms. No instance is asserted here.
the corresponding statement is not established by this declaration. The the corresponding statement contract below is now discharged by
`boundedSpreadNonNormality` in BoundedSpread.lean. Using these propositions as hypotheses does not supply their proofs.
-/
noncomputable section
namespace LambertDigits.Profiles.Adaptive

/-- Named proposition for Paper: prop:positive (Proposition F.32).
This definition states a proposition and does not supply a proof.
-/
def PositiveSpreadNormality : Prop :=
  ∀ (f : ℕ → ℕ) (ψ : ℕ → ℤ) (N : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (B : ℕ),
    IsFactorCount f → ProfileClass ψ N c Γ s → 2 ≤ B → SpreadDiverges s →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)

/-- Paper: prop:bounded (Proposition F.33), the endpoint contract discharged without assumptions by `boundedSpreadNonNormality`.
-/
def BoundedSpreadNonNormality : Prop :=
  ∀ (f : ℕ → ℕ) (ψ : ℕ → ℤ) (N : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (B : ℕ),
    IsFactorCount f → ProfileClass ψ N c Γ s → 2 ≤ B → BoundedSpread s →
      ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)

end LambertDigits.Profiles.Adaptive
