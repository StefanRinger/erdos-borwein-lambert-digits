import LambertDigits.Arithmetic.Model.ModelAtomLaws

/-! The uniform small-atom proposition names the literal small-atom inequality
from equation `wcrt:small`, with uniform thresholds. It is the definition of a proposition, not an additional axiom. The small-atom proof module establishes this proposition without an
assumption. The generic adapters may take it as a theorem parameter;
the supplied endpoints discharge it completely.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- The relative sieve comparison on the previously defined small-atom class.
The last power has natural exponent `2 * T.card + 1`.
All other quantifiers and side conditions agree with the existing
uniform model interface. -/
def smallAtomsUniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
          (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
          ∀ hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q,
          ∀ s : Fin Q, ∀ hS : (probe N Q s).Nonempty,
            smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).1.pos) ≤
              (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) +
                3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) *
                  (2 * Real.log N) ^ (2 * T.card + 1)

end LambertDigits.Sieve
