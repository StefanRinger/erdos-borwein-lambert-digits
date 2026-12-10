import LambertDigits.Normality.Divergence.Converse.MatrixPeriodicTransport

/-! Named construction input for the fractional coefficient-to-orbit step.
    This is a proposition in theorem hypotheses, not a new axiom. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the exact fractional
    periodic coefficient approximation input for arbitrary Pisot matrices.
    The implementation is a separate theorem; this definition asserts nothing. -/
def FractionalPeriodicTransfer : Prop :=
  ∀ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ), IsPisotMatrix A β →
    ∀ (v : Fin q → ℤ) (u : ℕ → ℤ),
    (∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ)^e) →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ),
    (∀ R : ℕ, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ)) →
    ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) →
    (∀ R N : ℕ,
      (∑ n ∈ Icc 1 N, |((u n-uR R (n : ℤ) : ℤ) : ℝ)|^η) ≤ t R*(N : ℝ)) →
    MeanPeriodicApproximation (matrixOrbit A (matrixSeriesPoint A β v u))

#print axioms FractionalPeriodicTransfer
end LambertDigits.Normality.Divergence.Converse
