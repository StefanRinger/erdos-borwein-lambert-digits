/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.DistanceSI
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem

/-!
# Closing the free-scale short-interval input

This file inserts the existing proved MRT theorem into the independently
checkable calculation of `DistanceSI`. No additional analytic hypothesis
is retained.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- Paper: prop:AS-distance (Proposition E.12), the unconditional SI input. -/
theorem distanceSI : DistanceSIInput :=
  distanceSI_of_mrt mrtShortExponentialInput

/-- Paper: prop:AS-distance (Proposition E.12), SI at any admissible free scale. -/
theorem distanceSIOfScale (A₀ : ℕ) (hA₀ : 1000 ≤ A₀) :
    ∃ B₀ L₀ : ℝ, 1 ≤ B₀ ∧ 2 ≤ L₀ ∧
      ∀ L X : ℝ, L₀ ≤ L → 0 < X → L ^ A₀ ≤ Real.log X / 3 →
        ∀ g f : ℕ → ℂ,
          UnitBoundedMultiplicative g → UnitBoundedMultiplicative f →
          (∀ p : ℕ, p.Prime → p ∉ completionPrimes L → f p = g p) →
          DistanceLowerBound g (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ))
            (24 * Real.log L) →
          ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
            ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ShortIntervalCondition B₀ L x η f :=
  distanceSIOfScale_of_mrt mrtShortExponentialInput A₀ hA₀

#print axioms distanceSI
#print axioms distanceSIOfScale

end LambertDigits.Correlation.Construction
