import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The literal counting function of ordered positive factorizations

`orderedDivisorCount k n` counts ordered `k`-tuples of positive natural
numbers with product `n`. This definition does not impose a local Euler
formula or multiplicativity as a hypothesis.
-/

open scoped BigOperators

namespace LambertDigits.Applications.Classical

/-- The ordered positive factorizations actually counted. -/
def OrderedFactorizations (k n : ℕ) :=
  {v : Fin k → ℕ // (∀ i, 0 < v i) ∧ ∏ i, v i = n}

/-- The generalized divisor function `d_k` in the sense of the paper. -/
noncomputable def orderedDivisorCount (k n : ℕ) : ℕ :=
  Nat.card (OrderedFactorizations k n)

/-- An integer coefficient adapter for the class `M_k`. -/
noncomputable def orderedDivisorCoefficients (k n : ℕ) : ℤ :=
  orderedDivisorCount k n

end LambertDigits.Applications.Classical
