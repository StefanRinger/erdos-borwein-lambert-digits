import LambertDigits.MultiValue.Model.Exponential.RealCoverageFinite
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PermutationOrbitWeights

/-! # The real-size pivot count depends only on the complete card multiset

The construction records whole cards. These
invariance statements allow the actual selected count to be read from
that record, without restoring original-site marks on equal cards.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

variable {ι β Card : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [DecidableEq Card]

theorem card_filter_card_eq_of_valueMultiset_eq (q v : ι → Card)
    (h : valueMultiset q = valueMultiset v) (P : Card → Prop) :
    (univ.filter (fun j => P (q j))).card = (univ.filter (fun j => P (v j))).card := by
  obtain ⟨σ, _, hσ⟩ := mem_image.mp ((mem_orbitAssignments_iff_multiset q v).mpr h.symm)
  rw [← hσ]
  symm
  apply card_bij (fun j _ => σ.symm j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  · intro i _ j _ hij
    exact σ.symm.injective hij
  · intro j hj
    refine ⟨σ j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.symm_apply_apply j⟩
    simpa only [permutedValue, Equiv.symm_apply_apply] using (mem_filter.mp hj).2

theorem card_exists_iff_of_valueMultiset_eq (q v : ι → Card)
    (h : valueMultiset q = valueMultiset v) (P : Card → Prop) :
    (∃ j, P (q j)) ↔ ∃ j, P (v j) := by
  have hc := card_filter_card_eq_of_valueMultiset_eq q v h P
  constructor
  · rintro ⟨j, hj⟩
    have hp : 0 < (univ.filter (fun i => P (q i))).card :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    rw [hc] at hp
    obtain ⟨i, hi⟩ := card_pos.mp hp
    exact ⟨i, (mem_filter.mp hi).2⟩
  · rintro ⟨j, hj⟩
    have hp : 0 < (univ.filter (fun i => P (v i))).card :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    rw [← hc] at hp
    obtain ⟨i, hi⟩ := card_pos.mp hp
    exact ⟨i, (mem_filter.mp hi).2⟩

theorem cardOccupiedBottoms_eq_of_valueMultiset_eq (q v : ι → Card)
    (h : valueMultiset q = valueMultiset v) (I : Finset β) (bottom : β → Set Card) :
    cardOccupiedBottoms univ q I bottom = cardOccupiedBottoms univ v I bottom := by
  ext i
  simp only [cardOccupiedBottoms, mem_filter, mem_univ, true_and]
  exact and_congr_right (fun _ => card_exists_iff_of_valueMultiset_eq q v h
    (fun c => c ∈ bottom i))

/-- reserve qualification and bottom occupancy
are invariants of the complete unmarked card multiset.
-/
theorem cardActivePivotCount_eq_of_valueMultiset_eq (q v : ι → Card)
    (h : valueMultiset q = valueMultiset v) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) (threshold : ℝ) :
    cardActivePivotCount univ q I bottom reserve threshold =
      cardActivePivotCount univ v I bottom reserve threshold := by
  have hr : (cardReserveSites univ q reserve).card =
      (cardReserveSites univ v reserve).card :=
    card_filter_card_eq_of_valueMultiset_eq q v h (fun c => c ∈ reserve)
  unfold cardActivePivotCount
  rw [hr, cardOccupiedBottoms_eq_of_valueMultiset_eq q v h I bottom]

/-- The selected real-size pivot count is measurable with respect to
the full-card multiset, including the actual typicality restriction. -/
theorem realCellPivotCount_eq_of_valueMultiset_eq (q v : ι → Card)
    (h : valueMultiset q = valueMultiset v) (typical : Card → Prop) (size : Card → ℝ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) :
    realCellPivotCount (univ.filter (fun j => typical (q j)))
        (fun j => size (q j)) b H k L blocks threshold =
      realCellPivotCount (univ.filter (fun j => typical (v j)))
        (fun j => size (v j)) b H k L blocks threshold := by
  rw [← cardActivePivotCount_eq_realCellPivotCount,
    ← cardActivePivotCount_eq_realCellPivotCount]
  exact cardActivePivotCount_eq_of_valueMultiset_eq q v h _ _ _ _

#print axioms cardActivePivotCount_eq_of_valueMultiset_eq
#print axioms realCellPivotCount_eq_of_valueMultiset_eq

end LambertDigits.MultiValue.Model.Exponential
