import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # Pair statistics with the actual word length

Paper: Proposition B.36(i), `eq:arith-pair-coupling-error`, lines 1482–1488.
Each hit of a fixed target cell reads a different position j in the same
word. Thus the number of hits is at most L′ and the full ordered pair
statistic is at most L′·I. This also holds outside the coupling good
event and for every hypothetical choice of read values.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

/-- Hitting offsets inject into the positions of a fixed word. -/
theorem hits_le_read_length_of_sources {J k d s L : ℕ}
    (x : Fin k → Finset (Fin J)) (a : Fin J) (hd : 0 < d)
    (hread : ∀ i : Fin k, a ∈ x i →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = i.val) :
    ReadField.hits x a ≤ L := by
  have hs (i : Fin k) (hi : a ∈ x i) :
      1 ≤ positionsIndex d s i.val ∧ positionsIndex d s i.val ≤ L ∧
        sourceShift d s (positionsIndex d s i.val) = i.val := by
    obtain ⟨j, hj1, hjL, ht⟩ := hread i hi
    rw [positions_index_eq hd ht]
    exact ⟨hj1, hjL, ht⟩
  have hh : (univ.filter (fun i : Fin k => a ∈ x i)).card ≤ (Icc 1 L).card := by
    apply card_le_card_of_injOn (fun i : Fin k => positionsIndex d s i.val)
    · intro i hi
      have h := hs i (mem_filter.mp hi).2
      exact mem_Icc.mpr ⟨h.1, h.2.1⟩
    · intro i hi i' hi' heq
      have h := (hs i (mem_filter.mp hi).2).2.2
      have h' := (hs i' (mem_filter.mp hi').2).2.2
      exact Fin.ext (h.symm.trans ((congrArg (sourceShift d s) heq).trans h'))
  simpa only [ReadField.hits, Nat.card_Icc, Nat.add_sub_cancel] using hh

/-- Hypothetical reading values may be chosen arbitrarily for all sources. -/
theorem hits_target_list_le_read_length {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (x0 ell L s k : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (y : Fin k → ℕ)
    (a : Fin (ds.card * (ell - x0))) :
    ReadField.hits (fun i : Fin k => targetList ds x0 ell L s κ retained i.val (y i)) a ≤ L := by
  let c := (cellsEncoding ds x0 ell).symm a
  have hd : c.val.1 ∈ ds := (mem_product.mp c.property).1
  apply hits_le_read_length_of_sources _ a (hpos _ hd)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, ht, _⟩ := mem_raw_target_list_iff.mp hraw
  exact ⟨j, hj1, hjL, ht⟩

/-- The same position argument for the actual arithmetic plus lists. -/
theorem hits_plus_list_le_read_length {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (x0 ell L s n k : ℕ)
    (retained : ℕ → Prop) (a : Fin (ds.card * (ell - x0))) :
    ReadField.hits (fun i : Fin k => plusList ds x0 ell L s n retained i.val) a ≤ L := by
  let c := (cellsEncoding ds x0 ell).symm a
  have hd : c.val.1 ∈ ds := (mem_product.mp c.property).1
  apply hits_le_read_length_of_sources _ a (hpos _ hd)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, ht, _⟩ := mem_raw_plus_list_iff.mp hraw
  exact ⟨j, hj1, hjL, ht⟩

/-- A general finite pair value: the hit bound times the incidence sum. -/
theorem pair_statistic_le_of_hits_and_card_sum {J k L I : ℕ}
    (x : Fin k → Finset (Fin J)) (hL : ∀ a, ReadField.hits x a ≤ L)
    (hI : ∑ i, (x i).card ≤ I) : pairStatistic x ≤ (L : ℝ) * I := by
  have hh : (∑ a : Fin J, ReadField.hits x a * (ReadField.hits x a - 1)) ≤ L * I := by
    calc
      _ ≤ ∑ a : Fin J, L * ReadField.hits x a := by
        apply sum_le_sum
        intro a _
        have hsub : ReadField.hits x a - 1 ≤ L := (Nat.sub_le _ _).trans (hL a)
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (ReadField.hits x a) hsub
      _ = L * ∑ i, (x i).card := by rw [← mul_sum, ReadField.sum_hits_eq_sum_card]
      _ ≤ _ := Nat.mul_le_mul_left L hI
  unfold pairStatistic
  simp_rw [nat_factorial_two_cast]
  exact_mod_cast hh

namespace PaperArray
open PaperParameter

theorem list_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) (a : Fin (J Y η)) :
    ReadField.hits (fun i => list Y η gut s i (y i)) a ≤ LPrime Y :=
  hits_target_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ y a

theorem model_lists_path_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) (a : Fin (J Y η)) :
    ReadField.hits (modelListsPath Y η gut s nz) a ≤ LPrime Y :=
  list_hits_le_read_length Y η gut s _ a

theorem arith_list_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (J Y η)) :
    ReadField.hits (arithList Y η gut s n) a ≤ LPrime Y :=
  hits_plus_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ a

theorem full_arith_list_hits_le_read_length (Y η : ℝ) (s : Fin (Q Y))
    (n : ℕ) (a : Fin (J Y η)) :
    ReadField.hits (fullArithList Y η s n) a ≤ LPrime Y :=
  hits_plus_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ a

theorem hypothetical_list_card_sum_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    (∑ i : Fin (k Y), (list Y η gut s i (y i)).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i _
      unfold list
      rw [card_target_list]
      exact card_raw_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem hypothetical_list_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    pairStatistic (fun i => list Y η gut s i (y i)) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _ (list_hits_le_read_length Y η gut s y)
    (hypothetical_list_card_sum_le Y η gut s y)

theorem model_lists_path_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    pairStatistic (modelListsPath Y η gut s nz) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (model_lists_path_hits_le_read_length Y η gut s nz)
    (model_lists_path_card_sum_le Y η gut s nz)

theorem full_arith_list_pair_statistic_le_read_length (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList Y η s n) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (full_arith_list_hits_le_read_length Y η s n)
    (full_arith_list_card_sum_le Y η s n)

theorem arith_list_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList Y η gut s n) ≤ (LPrime Y : ℝ) * I Y η :=
  (pairStatistic_mono (arith_list_subset_full Y η gut s n)).trans
    (full_arith_list_pair_statistic_le_read_length Y η s n)

#print axioms list_hits_le_read_length
#print axioms model_lists_path_pair_statistic_le_read_length
#print axioms arith_list_pair_statistic_le_read_length
#print axioms full_arith_list_pair_statistic_le_read_length

end PaperArray
end LambertDigits.Arithmetic.Model
