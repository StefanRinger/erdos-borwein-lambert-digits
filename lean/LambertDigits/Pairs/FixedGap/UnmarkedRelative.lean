import LambertDigits.Pairs.FixedGap.PeriodicLaw
import LambertDigits.Pairs.FixedGap.RecordedIndicator

/-! # The unmarked t=1 specialization of the uniform local law -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the actual finite phase
coefficient is exactly one when t=1 and every mark is retained. -/
theorem unmarkedPhaseCoefficient {c : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c 1)
    (b : ℕ) (m : ℤ) (u : ℝ) :
    periodicPhaseCoefficient d b m (fun _ => True) u = 1 := by
  have hQ : (modelPeriod u : ℝ) ≠ 0 := by exact_mod_cast (modelPeriod_pos u).ne'
  simp [periodicPhaseCoefficient, recordedPhase, hQ]

/-- Paper: cor:single-gap (Corollary 4.7), the exact exponent count
has relative the corresponding statement error O(ν²ell⁻¹/⁴) for t=1, with no mark truncation.
-/
theorem unmarkedRelativeLaw (hProgressions : UniformProgressionLaw)
    {c : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c 1)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u-1| ≤
        C*relativeErrorRate u := by
  obtain ⟨C, hC, hweighted⟩ := periodicWeightedLaw hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hweighted, lambdaTendstoAtTop.eventually_ge_atTop 1]
      with u hu hlam
  have hpoly : ((1 : ℕ) : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
    simpa only [Nat.cast_one] using one_le_pow₀ hlam
  have h := hu 1 (by decide) (one_dvd _) hpoly (fun _ => True) (by intro n; rfl)
  rw [unmarkedPhaseCoefficient, mul_one] at h
  have he : periodicEqualityMass d b m (fun _ => True) u =
      dyadicEventMass (fun n => exponentDifference d b n = m) u := by
    unfold periodicEqualityMass dyadicEventMass
    congr 3
    ext n
    simp
  rw [he] at h
  have hp := centralMassPositive u
  have hd := div_le_div_of_nonneg_right h hp.le
  have hidentity : dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u-1 =
      (dyadicEventMass (fun n => exponentDifference d b n = m) u-centralMass u)/centralMass u := by
    field_simp
  rw [hidentity, abs_div, abs_of_pos hp]
  apply hd.trans_eq
  field_simp

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.unmarkedRelativeLaw
