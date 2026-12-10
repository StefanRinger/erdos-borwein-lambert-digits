import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.FiniteMixture
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Mixture

/-! # Exact event-record entropy on the actual finite source

Selective copy of the profile-independent event-entropy block.
No independence between the event, the observable, or a remainder is used.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.PositiveEntropy
open LambertDigits.Averages

variable {ι α β : Type*} [DecidableEq α]

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
def eventMass (S : Sample ι) (E : ι → Prop) : ℝ :=
  ∑ i ∈ S.s with E i, S.w i

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventMassNonneg (S : Sample ι) (E : ι → Prop) :
    0 ≤ eventMass S E :=
  sum_nonneg fun i hi => S.w_nonneg i (mem_filter.mp hi).1

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventMassLeOne (S : Sample ι) (E : ι → Prop) :
    eventMass S E ≤ 1 := by
  rw [← S.sum_w]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i hi _ => S.w_nonneg i hi)

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventMassAddComplement (S : Sample ι) (E : ι → Prop) :
    eventMass S E + eventMass S (fun i => ¬ E i) = 1 := by
  unfold eventMass
  rw [sum_filter_add_sum_filter_not, S.sum_w]

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
def eventSample (S : Sample ι) (E : ι → Prop)
    (hp : 0 < eventMass S E) : Sample ι :=
  Sample.ofWeights (S.s.filter E) S.w
    (fun i hi => S.w_nonneg i (mem_filter.mp hi).1) hp

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventSampleLaw (S : Sample ι) (E : ι → Prop)
    (hp : 0 < eventMass S E) (X : ι → α) (a : α) :
    (eventSample S E hp).law X a =
      (∑ i ∈ S.s with E i ∧ X i = a, S.w i) / eventMass S E := by
  change (∑ i ∈ (S.s.filter E).filter (fun i => X i = a),
      S.w i / eventMass S E) = _
  rw [← sum_div, filter_filter]

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
def eventRecord (E : ι → Prop) (X : ι → α) (i : ι) : Option α :=
  if E i then some (X i) else none

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventRecordLawNone (S : Sample ι) (E : ι → Prop) (X : ι → α) :
    S.law (eventRecord E X) none = 1 - eventMass S E := by
  have hf : S.s.filter (fun i => eventRecord E X i = none) =
      S.s.filter (fun i => ¬ E i) := by
    ext i
    by_cases hi : E i <;> simp [eventRecord, hi]
  have h := eventMassAddComplement S E
  rw [Sample.law, hf]
  have hnot : (∑ i ∈ S.s with ¬ E i, S.w i) =
      eventMass S (fun i => ¬ E i) := by
    unfold eventMass
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_filter]
  rw [hnot]
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventRecordLawSome (S : Sample ι) (E : ι → Prop)
    (X : ι → α) (hp : 0 < eventMass S E) (a : α) :
    S.law (eventRecord E X) (some a) =
      eventMass S E * (eventSample S E hp).law X a := by
  have hf : S.s.filter (fun i => eventRecord E X i = some a) =
      S.s.filter (fun i => E i ∧ X i = a) := by
    ext i
    by_cases hi : E i <;> simp [eventRecord, hi]
  rw [Sample.law, hf, eventSampleLaw]
  field_simp [hp.ne']

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventRecordEntropyZero (S : Sample ι) (E : ι → Prop)
    (X : ι → α) (hp : eventMass S E = 0) :
    S.H (eventRecord E X) = 0 := by
  apply S.H_eq_zero_of_eq_on_positive _ none
  intro i hi hwi
  have hn : ¬ E i := by
    intro hEi
    have hw : S.w i ≤ eventMass S E :=
      single_le_sum (fun j hj => S.w_nonneg j (mem_filter.mp hj).1)
        (mem_filter.mpr ⟨hi, hEi⟩)
    linarith
  simp [eventRecord, hn]

/-- Paper: prop:positive (Proposition F.32), the actual finite event record.
-/
theorem eventRecordEntropy (S : Sample ι) (E : ι → Prop)
    (X : ι → α) (hp : 0 < eventMass S E) :
    S.H (eventRecord E X) =
      binEntropy (eventMass S E) / log 2 +
        eventMass S E * (eventSample S E hp).H X := by
  let T := eventSample S E hp
  let A : Finset α := T.s.image X
  have hnone : (none : Option α) ∉ A.image some := by simp
  have hvalues : ∀ i ∈ S.s,
      eventRecord E X i ∈ insert none (A.image some) := by
    intro i hi
    by_cases hEi : E i
    · rw [eventRecord, if_pos hEi]
      apply mem_insert_of_mem
      apply mem_image_of_mem
      exact mem_image_of_mem X (mem_filter.mpr ⟨hi, hEi⟩)
    · simp [eventRecord, hEi]
  have himage :
      (∑ a ∈ A.image some, negMulLog (S.law (eventRecord E X) a)) =
        ∑ a ∈ A, negMulLog (S.law (eventRecord E X) (some a)) := by
    apply sum_image
    intro a _ b _ hab
    exact Option.some.inj hab
  have htotal : ∑ a ∈ A, T.law X a = 1 := T.sum_law X
  rw [S.H_eq_sum_of_mapsTo _ _ hvalues, sum_insert hnone, himage,
    eventRecordLawNone]
  simp_rw [eventRecordLawSome S E X hp, negMulLog_mul]
  change (negMulLog (1 - eventMass S E) +
      ∑ a ∈ A, (T.law X a * negMulLog (eventMass S E) +
        eventMass S E * negMulLog (T.law X a))) / log 2 = _
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, htotal, one_mul,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change _ = _ + eventMass S E * ((∑ a ∈ A, negMulLog (T.law X a)) / log 2)
  ring

#print axioms eventMassAddComplement
#print axioms eventRecordEntropyZero
#print axioms eventRecordEntropy

end LambertDigits.Profiles.Adaptive.PositiveEntropy
