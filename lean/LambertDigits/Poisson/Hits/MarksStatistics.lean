import LambertDigits.Poisson.Hits.MarksComparison
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer

/-! # Sharp finite statistical bounds for the marked array -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

/-- Forgetting a mark can only increase the hit count of a fixed cell;
the source mark may depend on the individual source. -/
theorem hits_marks_lift_le {J G k : ℕ}
    (x : Fin k → Finset (Fin J)) (label : Fin k → Fin J → Fin G)
    (a : Fin (J * G)) :
    LambertDigits.Arithmetic.Model.ReadField.hits (fun i => marksListLift (label i) (x i)) a ≤
      LambertDigits.Arithmetic.Model.ReadField.hits x (marksCellProjection a) := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, marks_list_lift_projection_mem (mem_filter.mp hi).2⟩

namespace TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem list_card_sum_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    (∑ i : Fin (k Y), (list Y η R hR gut s i (y i)).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i _
      unfold list heightsList
      rw [card_marks_list_lift, card_minus_target_list]
      exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem list_hits_le_read_length (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ)
    (a : Fin (J Y η * G R)) :
    ReadField.hits (fun i => list Y η R hR gut s i (y i)) a ≤ LPrime Y := by
  apply (hits_marks_lift_le (fun i => heightsList Y η gut s i (y i))
    (fun i => labelCode Y η R hR s i.val) a).trans
  exact hits_minus_target_list_le_read_length (fun _ hd => dilations_pos hd)
    _ _ _ _ _ _ _ y _

theorem model_lists_path_pair_statistic_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    pairStatistic (modelListsPath Y η R hR gut s nz) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (list_hits_le_read_length Y η R hR gut s _)
    (list_card_sum_le Y η R hR gut s _)

theorem arith_list_card_sum_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k Y), (arithList Y η R hR gut s n i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i _
      unfold arithList arithHeightsList
      rw [card_marks_list_lift, card_minus_target_list]
      exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem arith_list_hits_le_read_length (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ)
    (a : Fin (J Y η * G R)) :
    ReadField.hits (arithList Y η R hR gut s n) a ≤ LPrime Y := by
  apply (hits_marks_lift_le (arithHeightsList Y η gut s n)
    (fun i => arithLabelCode Y η R hR n i.val) a).trans
  exact hits_minus_target_list_le_read_length (fun _ hd => dilations_pos hd)
    _ _ _ _ _ _ _ (fun _ => 0) _

theorem arith_list_pair_statistic_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList Y η R hR gut s n) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (arith_list_hits_le_read_length Y η R hR gut s n)
    (arith_list_card_sum_le Y η R hR gut s n)

def weightStatistics {J k R : ℕ} (π : LambertDigits.Digits.Laws.MarkDensity)
    (x : Fin k → Finset (Fin (J * G R))) : ℝ := ∑ i, ∑ a ∈ x i, target π R a

theorem weight_statistics_nonneg {J k R : ℕ} {π : LambertDigits.Digits.Laws.MarkDensity}
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (hR : 1 ≤ R)
    (x : Fin k → Finset (Fin (J * G R))) : 0 ≤ weightStatistics π x := by
  exact sum_nonneg fun _ _ => sum_nonneg fun a _ => target_nonneg hπ R hR a

theorem weight_statistics_le_card_sum {J k R : ℕ} {π : LambertDigits.Digits.Laws.MarkDensity}
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (hR : 1 ≤ R)
    (x : Fin k → Finset (Fin (J * G R))) :
    weightStatistics π x ≤ (∑ i, (x i).card : ℕ) := by
  unfold weightStatistics
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _a ∈ x i, (1 : ℝ) := sum_le_sum (fun a _ => target_le_one hπ R hR a)
    _ = _ := by simp

theorem model_lists_path_weight_statistics_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ))
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π) :
    weightStatistics π (modelListsPath Y η R hR gut s nz) ≤ I Y η :=
  (weight_statistics_le_card_sum hπ hR _).trans
    (by exact_mod_cast (list_card_sum_le Y η R hR gut s
      (fun i => poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i)))

theorem arith_list_weight_statistics_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π) :
    weightStatistics π (arithList Y η R hR gut s n) ≤ I Y η :=
  (weight_statistics_le_card_sum hπ hR _).trans
    (by exact_mod_cast arith_list_card_sum_le Y η R hR gut s n)

#print axioms model_lists_path_pair_statistic_le
#print axioms arith_list_pair_statistic_le
#print axioms model_lists_path_weight_statistics_le

end TauArray
end LambertDigits.Poisson.Hits
