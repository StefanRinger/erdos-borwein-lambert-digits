import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ColoredExcessCode

/-!
# Reconstructing the actual general-G record from an outside count and excesses

The outside multiset is recovered by adding its missing singleton entries
to the recorded repeated outside exponents. The inside multiset contains
only repeated exponents. Both repeated multisets are encoded as positive
excesses v-1, with their two colors. Thus the actual residual record is
determined by V, the number of positive outside factors, and the explicit
ternary excess code. Its code length equals the literal sum of v_p-1.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

/-- Only repeated positive exponents contribute excess information. -/
def repeatedExcess (m : Multiset ℕ) : Multiset ℕ :=
  (m.filter fun r => 2 ≤ r).map (fun r => r-1)

theorem repeatedExcess_positive (m : Multiset ℕ) : ∀ r ∈ repeatedExcess m, 0 < r := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hr
  have hv2 := (Multiset.mem_filter.mp hv).2
  omega

theorem repeatedExcess_map_succ (m : Multiset ℕ) :
    (repeatedExcess m).map (fun r => r+1) = m.filter (fun r => 2 ≤ r) := by
  unfold repeatedExcess
  rw [Multiset.map_map]
  trans (m.filter (fun r => 2 ≤ r)).map id
  · apply Multiset.map_congr rfl
    intro r hr
    have hr2 := (Multiset.mem_filter.mp hr).2
    dsimp
    omega
  · exact Multiset.map_id _

theorem positiveMultiset_reconstruct (m : Multiset ℕ) (hpos : ∀ r ∈ m, 0 < r) :
    Multiset.replicate (m.card-(repeatedExcess m).card) 1 +
      (repeatedExcess m).map (fun r => r+1) = m := by
  have hrepeat : m.filter (fun r => ¬r = 1) = m.filter (fun r => 2 ≤ r) := by
    apply Multiset.filter_congr
    intro r hr
    have hp := hpos r hr
    omega
  have hsplit := Multiset.filter_add_not (fun r => r = 1) m
  rw [hrepeat, Multiset.filter_eq'] at hsplit
  have hcard := congrArg Multiset.card hsplit
  simp only [Multiset.card_add, Multiset.card_replicate] at hcard
  have hexcessCard : (repeatedExcess m).card = (m.filter fun r => 2 ≤ r).card :=
    Multiset.card_map _ _
  have hone : m.card-(repeatedExcess m).card = m.count 1 := by omega
  rw [hone, repeatedExcess_map_succ]
  exact hsplit

namespace GCoefficientRecord

def Valid (w : GCoefficientRecord) : Prop :=
  (∀ r ∈ w.outsidePositive, 0 < r) ∧ (∀ r ∈ w.insideRepeated, 2 ≤ r)

def outsideCount (w : GCoefficientRecord) : ℕ := w.outsidePositive.card

def coloredExcess (w : GCoefficientRecord) : ColoredExcessRecord where
  outside := repeatedExcess w.outsidePositive
  inside := repeatedExcess w.insideRepeated
  outside_pos := repeatedExcess_positive _
  inside_pos := repeatedExcess_positive _

/-- Literal inverse on valid actual records. No singleton count is stored
separately: it is reconstructed as V minus the repeated outside count. -/
def reconstruct (V : ℕ) (e : ColoredExcessRecord) : GCoefficientRecord where
  outsidePositive := Multiset.replicate (V-e.outside.card) 1 + e.outside.map (fun r => r+1)
  insideRepeated := e.inside.map (fun r => r+1)

theorem reconstruct_compression (w : GCoefficientRecord) (hw : w.Valid) :
    reconstruct w.outsideCount w.coloredExcess = w := by
  cases w with
  | mk outside inside =>
      change GCoefficientRecord.mk
        (Multiset.replicate (outside.card-(repeatedExcess outside).card) 1 +
          (repeatedExcess outside).map (fun r => r+1))
        ((repeatedExcess inside).map (fun r => r+1)) = GCoefficientRecord.mk outside inside
      congr 1
      · exact positiveMultiset_reconstruct outside hw.1
      · rw [repeatedExcess_map_succ]
        exact Multiset.filter_eq_self.mpr hw.2

/-- Determination by the real outside count and the real colored excesses. -/
theorem eq_of_compressed_eq {w w' : GCoefficientRecord} (hw : w.Valid) (hw' : w'.Valid)
    (hv : w.outsideCount = w'.outsideCount) (he : w.coloredExcess = w'.coloredExcess) : w = w' := by
  rw [← reconstruct_compression w hw, ← reconstruct_compression w' hw', hv, he]

theorem compression_injective : Function.Injective
    (fun w : {w : GCoefficientRecord // w.Valid} => (w.val.outsideCount, w.val.coloredExcess)) := by
  intro w w' h
  apply Subtype.ext
  exact eq_of_compressed_eq w.property w'.property (congrArg Prod.fst h) (congrArg Prod.snd h)

end GCoefficientRecord

variable {ι : Type*} [DecidableEq ι]

theorem generalGCoefficientRecord_valid (P inside : Finset ι) (v : ι → ℕ) :
    (generalGCoefficientRecord P inside v).Valid :=
  ⟨fun _ hr => generalGCoefficientRecord_outside_positive P inside v hr,
    fun _ hr => generalGCoefficientRecord_inside_repeated P inside v hr⟩

theorem generalG_outsideCount_eq (P inside : Finset ι) (v : ι → ℕ) :
    (generalGCoefficientRecord P inside v).outsideCount =
      (P.filter fun p => p ∉ inside ∧ 0 < v p).card := by
  simp only [GCoefficientRecord.outsideCount, generalGCoefficientRecord,
    Multiset.card_map, Finset.card_def]

/-- Zero and singleton exponents add zero to the actual excess sum. -/
theorem repeatedExcess_sum_map (P : Finset ι) (v : ι → ℕ) :
    (repeatedExcess (P.val.map v)).sum = ∑ p ∈ P, (v p-1) := by
  simp only [repeatedExcess, Multiset.filter_map, Multiset.map_map,
    Function.comp_def, ← Finset.filter_val]
  change (∑ p ∈ P.filter (fun p => 2 ≤ v p), (v p-1)) = ∑ p ∈ P, (v p-1)
  apply sum_filter_of_ne
  intro p _ hp
  omega

/-- The code length is the literal colored repeated-excess weight, not an
upper bound or an entropy assumption. Each prime contributes v_p-1. -/
theorem generalG_coloredExcess_weight (P inside : Finset ι) (v : ι → ℕ) :
    (generalGCoefficientRecord P inside v).coloredExcess.weight = ∑ p ∈ P, (v p-1) := by
  change (repeatedExcess ((P.filter fun p => p ∉ inside ∧ 0 < v p).val.map v)).sum +
    (repeatedExcess ((P.filter fun p => p ∈ inside ∧ 2 ≤ v p).val.map v)).sum = _
  rw [repeatedExcess_sum_map, repeatedExcess_sum_map, sum_filter, sum_filter,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hi : p ∈ inside
  · by_cases hv : 2 ≤ v p
    · simp [hi, hv]
    · have hz : v p-1 = 0 := by omega
      simp [hi, hv, hz]
  · by_cases hv : 0 < v p
    · simp [hi, hv]
    · have hz : v p = 0 := by omega
      simp [hi, hv, hz]

theorem generalG_coloredExcess_codeLength (P inside : Finset ι) (v : ι → ℕ) :
    (generalGCoefficientRecord P inside v).coloredExcess.codeLength = ∑ p ∈ P, (v p-1) := by
  rw [ColoredExcessRecord.codeLength_eq_weight, generalG_coloredExcess_weight]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
