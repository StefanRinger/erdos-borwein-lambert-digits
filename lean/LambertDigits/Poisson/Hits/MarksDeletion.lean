import LambertDigits.Poisson.Hits.MarksComparison

/-! # Restoring the marked arithmetic incidences -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def fullArithHeightsList (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    Finset (Fin (J Y η)) :=
  minusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (fun d t => LambertDigits.Digits.Laws.vTau ((n + t) / d)) (fun _ => True) i.val 0

/-- All arithmetic sources with all original cells; no deletion mask
and no exclusion of initial classes. -/
def fullArithList (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η * G R)) :=
  marksListLift (arithLabelCode Y η R hR n i.val) (fullArithHeightsList Y η s n i)

theorem arith_list_eq_ite (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    arithList Y η R hR gut s n i =
      if retained Y gut s i.val then fullArithList Y η R hR s n i else ∅ := by
  by_cases hi : retained Y gut s i.val
  · simp only [arithList, fullArithList, arithHeightsList,
      fullArithHeightsList, minusTargetList, rawMinusTargetList, if_pos hi, if_true]
  · rw [if_neg hi, arith_list_excluded Y η R hR gut s n i hi]

theorem arith_list_subset_full (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    arithList Y η R hR gut s n i ⊆ fullArithList Y η R hR s n i := by
  rw [arith_list_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem full_arith_list_card_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    (fullArithList Y η R hR s n i).card ≤
      (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
  unfold fullArithList fullArithHeightsList
  rw [card_marks_list_lift, card_minus_target_list]
  exact (card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _).trans_eq
    (by simp only [listsMultiplicity, if_true])

/-- Each deleted source incidence costs at most one marked cell. -/
theorem arith_list_difference_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    (fullArithList Y η R hR s n i \ arithList Y η R hR gut s n i).card ≤
      if retained Y gut s i.val then 0
        else (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
  rw [arith_list_eq_ite]
  by_cases hi : retained Y gut s i.val
  · simp [hi]
  · simp only [if_neg hi, sdiff_empty]
    exact full_arith_list_card_le Y η R hR s n i

theorem full_arith_list_card_sum_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k Y), (fullArithList Y η R hR s n i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card :=
      sum_le_sum (fun i _ => full_arith_list_card_le Y η R hR s n i)
    _ = ∑ t ∈ range (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val t).card :=
      Fin.sum_univ_eq_sum_range
        (fun t => (shiftIncidences (words Y η) (LPrime Y) s.val t).card) (k Y)
    _ ≤ _ := sum_shift_incidences_le (words Y η) (range (k Y)) (LPrime Y) s.val

#print axioms arith_list_difference_le
#print axioms full_arith_list_card_sum_le

end LambertDigits.Poisson.Hits.TauArray
