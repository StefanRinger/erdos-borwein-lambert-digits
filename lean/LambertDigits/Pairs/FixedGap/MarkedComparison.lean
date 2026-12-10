import LambertDigits.Pairs.FixedGap.PhaseComparison
import LambertDigits.Pairs.FixedGap.PeriodicRelativeLaw

/-! # The common fixed mark cutoff in the relative local law -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the exact count
and the literal phase density have one common relative approximation.
The fixed cuts and ε precede the limit in u; the the corresponding statement constant is unchanged.
-/
theorem markedRelativeComparison (hProgressions : UniformProgressionLaw)
    (hMismatch : RelativeMarkMismatch) {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℤ × ℤ)) (y k : ℕ),
      (∀ p ∈ d.S₀, p ≤ y) → 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ u : ℝ in atTop,
          |dyadicEventMass (exactEvent d b m S) u/centralMass u -
            dyadicEventMass (phaseEvent d b m S) u| ≤
              C*relativeErrorRate u + (modelPeriod u : ℝ)/u +
                14/LambertDigits.Correlation.Interface.lam u^5 + 8*markCutoffError y k + 2*ε := by
  obtain ⟨C, hC, hperiodic⟩ := periodicWeightedRelativeLaw hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  intro S y k hS hk ε hε
  let R := LambertDigits.Binary.typeModulus 1 y k
  have hR : 0 < R := LambertDigits.Binary.typeModulus_pos (by decide) y k
  filter_upwards [hperiodic, fixedModulusAdmissible R hR,
    hMismatch d b hb m y k hS hk 0 (Or.inl rfl) ε hε,
    hMismatch d b hb m y k hS hk b (Or.inr rfl) ε hε,
    phaseRecordedComparisonEventually d b m S y k hS,
    eventually_gt_atTop (0 : ℝ)] with u hper hmod hz hs hphase hu
  have hp := centralMassPositive u
  have hfirst : |dyadicEventMass (exactEvent d b m S) u/centralMass u -
      periodicEqualityMass d b m (cappedMarkEvent d b S y k) u/centralMass u| ≤
        2*(markCutoffError y k+ε) := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    apply (div_le_div_of_nonneg_right
      ((exactCappedMarkMassError d b m S y k hu hS).trans (add_le_add hz hs)) hp.le).trans_eq
    field_simp
    ring
  have hsecond := hper R hR hmod.1 hmod.2 (cappedMarkEvent d b S y k)
    (cappedMarkEventPeriodic d b S y k)
  rw [abs_sub_comm] at hphase
  have htriangle := (abs_sub_le
    (dyadicEventMass (exactEvent d b m S) u/centralMass u)
    (periodicEqualityMass d b m (cappedMarkEvent d b S y k) u/centralMass u)
    (dyadicEventMass (phaseEvent d b m S) u)).trans
      (add_le_add hfirst ((abs_sub_le _
        (dyadicEventMass (fun n => cappedMarkEvent d b S y k n ∧ recordedPhase d u b m n) u)
        _).trans (add_le_add hsecond hphase)))
  nlinarith

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.markedRelativeComparison
