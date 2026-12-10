import LambertDigits.Pairs.FixedGap.PeriodicCoefficient
import LambertDigits.Pairs.FixedGap.FiniteClassErrors

/-! # The uniform progression law with any bounded periodic mark -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the genuine the corresponding statement
law may be summed against every indicator of an admissible common period.
The error constant is unchanged and remains before all periods and marks.
-/
theorem periodicWeightedLaw (hProgressions : UniformProgressionLaw)
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ R : ℕ, 1 ≤ R → R ∣ modelPeriod u → (R : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
        ∀ g : ℕ → Prop, Function.Periodic g R →
          |periodicEqualityMass d b m g u - centralMass u*periodicPhaseCoefficient d b m g u| ≤
            C*centralMass u*relativeErrorRate u := by
  obtain ⟨C, hC, hestimate⟩ := hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hestimate, lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu hlam
  intro R hR hRQ hRbound g hg
  have hR0 : 0 < R := by omega
  have hE : 0 ≤ C*centralMass u*relativeErrorRate u := by
    have hp := (centralMassPositive u).le
    unfold relativeErrorRate
    positivity
  have h := sumWeightedClassErrors hR0 (univ.filter (fun r : Fin R => g r.val))
    (fun r => progressionMass d b m (r.val : ℤ) R u)
    (fun r => classFactor d b m (r.val : ℤ) R u)
    (centralMass u) (C*centralMass u*relativeErrorRate u) hE
    (fun r _ => hu R hR hRQ hRbound r.val)
  rw [periodicEqualityMassDecomposition d b m hR0 g hg u,
    periodicPhaseCoefficientDecomposition d b m hR0 g hg u]
  calc
    _ = |(∑ r ∈ univ.filter (fun r : Fin R => g r.val),
          progressionMass d b m (r.val : ℤ) R u) -
        centralMass u/R * (∑ r ∈ univ.filter (fun r : Fin R => g r.val),
          classFactor d b m (r.val : ℤ) R u)| := by
      simp only [sum_filter]
      congr 1
      ring
    _ ≤ _ := h

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.periodicWeightedLaw
