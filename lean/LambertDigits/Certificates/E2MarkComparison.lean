import LambertDigits.Certificates.E2MarkLaw
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTableCRT

/-! The comparison concerns the actual integer-valued mark law. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open LambertDigits.Digits.Laws LambertDigits.Averages LambertDigits.Averages.Ordinary

namespace LambertDigits.Certificates

noncomputable section

attribute [local instance] Classical.propDecidable

theorem integerMarkLaw_event_mass (π : MarkDensity) (hπ : marksDensities π)
    (P : ℕ → Prop) :
    (integerMarkLaw π hπ).real {u | P u} =
      ∑' u, if P u then integerMarkDensity π hπ u else 0 := by
  classical
  rw [← integral_indicator_one (show MeasurableSet {u | P u} from Set.to_countable _ |>.measurableSet),
    integerMarkLaw, integral_sum_dirac (by simp)]
  congr 1
  funext u
  simp only [ENNReal.toReal_ofReal (integerMarkDensity_nonneg π hπ u),
    smul_eq_mul, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs <;> simp

theorem integerMarkLaw_event_mass_le_of_tendsto (π : MarkDensity) (hπ : marksDensities π)
    (P : ℕ → Prop) {d : ℝ}
    (hd : Tendsto (prefixPredicateFrequency (fun n => P (markU n))) atTop (𝓝 d)) :
    (integerMarkLaw π hπ).real {u | P u} ≤ d := by
  classical
  rw [integerMarkLaw_event_mass]
  apply Real.tsum_le_of_sum_le
  · intro u
    change 0 ≤ if P u then integerMarkDensity π hπ u else 0
    split_ifs <;> first | exact integerMarkDensity_nonneg π hπ u | exact le_rfl
  intro s
  rw [← sum_filter]
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum (s.filter P) (fun u _ => tendsto_exactMarkFrequency π hπ u)) hd
  apply Eventually.of_forall
  intro N
  change (∑ u ∈ s.filter P, exactMarkFrequency u N) ≤
    prefixPredicateFrequency (fun n => P (markU n)) N
  rw [sum_exactMarkFrequency, prefixPredicateFrequency]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast card_le_card (show
    (Icc 1 N).filter (fun n => markU n ∈ s.filter P) ⊆
      (Icc 1 N).filter (fun n => P (markU n)) by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, hu⟩
    exact mem_filter.mpr ⟨hn, (mem_filter.mp hu).2⟩)

theorem prefixPredicateFrequency_compl (P : ℕ → Prop) {N : ℕ} (hN : 1 ≤ N) :
    prefixPredicateFrequency (fun n => ¬ P n) N = 1 - prefixPredicateFrequency P N := by
  classical
  have hcard := card_filter_add_card_filter_not (s := Icc 1 N) P
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcardR : (((Icc 1 N).filter P).card : ℝ) +
      (((Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) = N := by
    exact_mod_cast (by simpa using hcard :
      ((Icc 1 N).filter P).card + ((Icc 1 N).filter (fun n => ¬ P n)).card = N)
  unfold prefixPredicateFrequency
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div, add_comm]
  calc
    _ = (N : ℝ) / N := by
      congr 1
      convert hcardR using 1 <;> congr 3 <;> ext n <;> simp
    _ = 1 := div_self hN0

theorem tendsto_integerMarkLaw_event (π : MarkDensity) (hπ : marksDensities π)
    (P : ℕ → Prop) :
    Tendsto (prefixPredicateFrequency (fun n => P (markU n))) atTop
      (𝓝 ((integerMarkLaw π hπ).real {u | P u})) := by
  classical
  obtain ⟨d, hd⟩ := exists_markEvent_density P
  have hlo := integerMarkLaw_event_mass_le_of_tendsto π hπ P hd
  have hcompl : Tendsto (prefixPredicateFrequency (fun n => ¬ P (markU n))) atTop
      (𝓝 (1 - d)) := by
    apply (tendsto_const_nhds.sub hd).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (prefixPredicateFrequency_compl (fun n => P (markU n)) hN).symm
  have hhi := integerMarkLaw_event_mass_le_of_tendsto π hπ (fun u => ¬ P u) hcompl
  have hm : (integerMarkLaw π hπ).real {u | ¬ P u} =
      1 - (integerMarkLaw π hπ).real {u | P u} :=
    probReal_compl_eq_one_sub (Set.to_countable _ |>.measurableSet)
  rw [hm] at hhi
  have heq : d = (integerMarkLaw π hπ).real {u | P u} := by linarith
  simpa only [heq] using hd

theorem periodic_count_shift_eq (P : ℕ → Prop) {q : ℕ}
    (hp : Function.Periodic P q) : Nat.count (fun n => P (n + 1)) q = Nat.count P q := by
  classical
  have h₁ := Nat.count_succ (p := P) q
  have h₂ := Nat.count_succ' (p := P) q
  have hp0 : P q = P 0 := by simpa using hp 0
  rw [hp0] at h₁
  omega

theorem periodicMarkLaw_event_mass (K : ℕ) (P : ℕ → Prop) :
    (periodicMarkLaw K).real {u | P u} =
      (Nat.count (fun n => P (periodicMark K n)) (markPeriod K) : ℝ) / markPeriod K := by
  classical
  rw [← integral_indicator_one (show MeasurableSet {u | P u} from Set.to_countable _ |>.measurableSet),
    integral_periodicMarkLaw]
  change uniformMean (fun a : ZMod (markPeriod K) =>
    if P (periodicMark K a.val) then (1 : ℝ) else 0) = _
  rw [uniformMean_zmod_eq_range (fun n => if P (periodicMark K n) then (1 : ℝ) else 0)]
  congr 1
  simp [Nat.count_eq_card_filter_range, ← sum_filter]

theorem tendsto_periodicMarkLaw_event (K : ℕ) (P : ℕ → Prop) :
    Tendsto (prefixPredicateFrequency (fun n => P (periodicMark K n))) atTop
      (𝓝 ((periodicMarkLaw K).real {u | P u})) := by
  classical
  let Q : ℕ → Prop := fun n => P (periodicMark K n)
  have hQ : Function.Periodic Q (markPeriod K) := (periodicMark_periodic K).comp P
  have hshift : Function.Periodic (fun n => Q (n + 1)) (markPeriod K) := by
    intro n
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hQ (n + 1)
  rw [periodicMarkLaw_event_mass]
  have h := tendsto_periodic_count_frequency (fun n => Q (n + 1)) (markPeriod_pos K) hshift
  rw [periodic_count_shift_eq Q hQ] at h
  unfold prefixPredicateFrequency
  simpa only [card_positive_filter_eq_count_shift, Q] using h

theorem integerMarkLaw_periodic_event_error (π : MarkDensity) (hπ : marksDensities π)
    {K : ℕ} (hK : 1 ≤ K) (P : ℕ → Prop) :
    |(integerMarkLaw π hπ).real {u | P u} - (periodicMarkLaw K).real {u | P u}| ≤
      1 / (K : ℝ) := by
  have h := (tendsto_integerMarkLaw_event π hπ P).dist (tendsto_periodicMarkLaw_event K P)
  rw [Real.dist_eq] at h
  apply le_of_tendsto h
  exact Eventually.of_forall (fun N => by
    simpa only [Real.dist_eq] using markEvent_periodic_error P hK N)

#print axioms tendsto_integerMarkLaw_event
#print axioms integerMarkLaw_periodic_event_error

end
end LambertDigits.Certificates
