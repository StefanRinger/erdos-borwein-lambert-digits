import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! The named input GRHDirichlet. -/
namespace LambertDigits.PrimeInputs.Transcendence

/-- Nonvanishing of Dirichlet L-functions to the right of the critical line,
away from the principal character pole. This is a proposition used as an
explicit premise in a generic interface, not an added axiom or an asserted theorem.
-/
def GRHDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

end LambertDigits.PrimeInputs.Transcendence
