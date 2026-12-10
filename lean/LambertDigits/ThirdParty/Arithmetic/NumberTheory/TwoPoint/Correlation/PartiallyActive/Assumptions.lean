/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.PartiallyActive
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.CompletionInterface

/-!
# Explicit intermediate contracts for partially active AS

This file introduces propositions, never axioms. The short-interval contract
is separated from the assembly so that every remaining input can be named.
Its proof is supplied by `PartiallyActive.DistanceSI`.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface

/-- Paper: prop:AS-distance (Proposition E.12), the short-interval input after
changing the primes in the completion supply. All constants are absolute. -/
def DistanceSIInput : Prop :=
  ∃ B₀ Lsi : ℝ, 1 ≤ B₀ ∧ 2 ≤ Lsi ∧
    ∀ L : ℝ, Lsi ≤ L → ∀ X : ℝ, ShortIntervalRange X L →
      ∀ g f : ℕ → ℂ,
        UnitBoundedMultiplicative g → UnitBoundedMultiplicative f →
        (∀ p : ℕ, p.Prime → p ∉ completionPrimes L → f p = g p) →
        DistanceLowerBound g (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ))
          (24 * Real.log L) →
        ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
          ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ShortIntervalCondition B₀ L x η f

end LambertDigits.Correlation.Construction
