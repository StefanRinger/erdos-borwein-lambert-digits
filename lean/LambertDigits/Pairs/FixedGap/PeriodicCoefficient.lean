import LambertDigits.Pairs.FixedGap.PeriodicWeights
import LambertDigits.Pairs.FixedGap.ProgressionRounding

/-! # The common finite coefficient in the weighted progression law -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the sum of the
actual D-class factors is the one common recorded Q-residue density. -/
theorem periodicPhaseCoefficientDecomposition {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ)
    {R : ℕ} (hR : 0 < R) (g : ℕ → Prop) (hg : Function.Periodic g R) (u : ℝ) :
    periodicPhaseCoefficient d b m g u =
      (∑ r : Fin R, if g r.val then classFactor d b m (r.val : ℤ) R u else 0) / R := by
  let A := (range (modelPeriod u)).filter (recordedPhase d u b m)
  have he (r : Fin R) : classFactor d b m (r.val : ℤ) R u =
      ((R : ℝ)/modelPeriod u) * ((A.filter (fun n => n % R = r.val)).card : ℝ) := by
    unfold classFactor
    congr 3
    ext n
    simp only [A, recordedPhase, mem_filter, ← Int.natCast_mod, Int.natCast_inj,
      Nat.mod_eq_of_lt r.isLt]
    tauto
  have hcount := periodicWeightedCard A hR g hg
  have hcountR :
      (∑ r : Fin R, if g r.val then ((A.filter (fun n => n % R = r.val)).card : ℝ) else 0) =
      (((range (modelPeriod u)).filter (fun n => g n ∧ recordedPhase d u b m n)).card : ℝ) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hcount
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, A, filter_filter, and_comm] using hh
  simp_rw [he]
  have hs : (∑ r : Fin R, if g r.val then
      ((R : ℝ)/modelPeriod u) * ((A.filter (fun n => n % R = r.val)).card : ℝ) else 0) =
      ((R : ℝ)/modelPeriod u) *
        (∑ r : Fin R, if g r.val then ((A.filter (fun n => n % R = r.val)).card : ℝ) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hs, hcountR]
  unfold periodicPhaseCoefficient
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hQr : (modelPeriod u : ℝ) ≠ 0 := by exact_mod_cast (modelPeriod_pos u).ne'
  field_simp

/-- Paper: app:proof-single-gap (Appendix C.2), the actual common
coefficient lies in [0,1] before any asymptotic passage. -/
theorem periodicPhaseCoefficientBounds {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ) (g : ℕ → Prop) (u : ℝ) :
    0 ≤ periodicPhaseCoefficient d b m g u ∧ periodicPhaseCoefficient d b m g u ≤ 1 := by
  have hQr : (0 : ℝ) < modelPeriod u := by exact_mod_cast modelPeriod_pos u
  refine ⟨by unfold periodicPhaseCoefficient; positivity, ?_⟩
  unfold periodicPhaseCoefficient
  apply (div_le_one hQr).mpr
  exact_mod_cast (show ((range (modelPeriod u)).filter
    (fun n => g n ∧ recordedPhase d u b m n)).card ≤ modelPeriod u by
      simpa only [card_range] using card_le_card (filter_subset _ (range (modelPeriod u))))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.periodicPhaseCoefficientDecomposition
