import LambertDigits.Pairs.FixedGap.PeriodicLaw
import LambertDigits.Pairs.FixedGap.PeriodicRounding

/-! # The recorded phase law after exact normalization by p₀ -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the exact weighted
exponent count divided by the genuine p₀ equals its recorded phase mass
up to the relative the corresponding statement error and the actual total Q/u rounding cost.
-/
theorem periodicWeightedRelativeLaw (hProgressions : UniformProgressionLaw)
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ R : ℕ, 1 ≤ R → R ∣ modelPeriod u → (R : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
        ∀ g : ℕ → Prop, Function.Periodic g R →
          |periodicEqualityMass d b m g u/centralMass u -
            dyadicEventMass (fun n => g n ∧ recordedPhase d u b m n) u| ≤
              C*relativeErrorRate u + (modelPeriod u : ℝ)/u := by
  obtain ⟨C, hC, hweighted⟩ := periodicWeightedLaw hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hweighted, eventually_gt_atTop (0 : ℝ)] with u hweighted hu
  intro R hR hRQ hRbound g hg
  have hp := centralMassPositive u
  have hdiv := div_le_div_of_nonneg_right (hweighted R hR hRQ hRbound g hg) hp.le
  have he : periodicEqualityMass d b m g u/centralMass u - periodicPhaseCoefficient d b m g u =
      (periodicEqualityMass d b m g u-centralMass u*periodicPhaseCoefficient d b m g u)/centralMass u := by
    field_simp
  have hfirst : |periodicEqualityMass d b m g u/centralMass u -
      periodicPhaseCoefficient d b m g u| ≤ C*relativeErrorRate u := by
    rw [he, abs_div, abs_of_pos hp]
    apply hdiv.trans_eq
    field_simp
  have hsecond := periodicPhaseRounding d b m g hg hu hRQ
  rw [abs_sub_comm] at hsecond
  exact (abs_sub_le _ (periodicPhaseCoefficient d b m g u) _).trans
    (add_le_add hfirst hsecond)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.periodicWeightedRelativeLaw
