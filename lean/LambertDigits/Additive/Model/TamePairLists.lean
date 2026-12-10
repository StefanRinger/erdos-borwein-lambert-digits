import LambertDigits.Additive.Model.TamePairSources
import LambertDigits.Additive.Model.TameCouplingMean
import LambertDigits.Arithmetic.Model.PairReadLength

/-!
# Sharp pair statistics of the new model and source lists

The general incidence and reading-length theory remains unchanged.
The actual f-lists are identified with their source fibers. The global
budget is LPrime*I, independent of the candidate count k.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem plus_list_hits_le_read_length (f : ℕ → ℕ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (x0 ell L s n k : ℕ)
    (retained : ℕ → Prop) (a : Fin (ds.card * (ell - x0))) :
    ReadField.hits (fun i : Fin k => plusList f ds x0 ell L s n retained i.val) a ≤ L := by
  let c := (cellsEncoding ds x0 ell).symm a
  have hd : c.val.1 ∈ ds := (mem_product.mp c.property).1
  apply hits_le_read_length_of_sources _ a (hpos _ hd)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, ht, _⟩ := mem_raw_plus_list_iff.mp hraw
  exact ⟨j, hj1, hjL, ht⟩

theorem list_hits_le_read_length (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ)
    (a : Fin (TameParameters.J C Y η)) :
    ReadField.hits (fun i => list f C Y η gut s i (y i)) a ≤ TameParameters.LPrime C Y :=
  hits_target_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ y a

theorem hypothetical_list_card_sum_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    (∑ i : Fin (k C Y), (list f C Y η gut s i (y i)).card) ≤ TameParameters.I C Y η := by
  calc
    _ ≤ ∑ i : Fin (k C Y), listsMultiplicity (words Y η)
        (TameParameters.LPrime C Y) s.val (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i _
      unfold list
      rw [card_target_list]
      exact card_raw_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k C Y), listsMultiplicity (words Y η)
        (TameParameters.LPrime C Y) s.val (retained Y gut s) t :=
      Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k C Y))
      (TameParameters.LPrime C Y) s.val _

theorem hypothetical_list_pair_statistic_le_read_length (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    pairStatistic (fun i => list f C Y η gut s i (y i)) ≤
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η :=
  pair_statistic_le_of_hits_and_card_sum _ (list_hits_le_read_length f C Y η gut s y)
    (hypothetical_list_card_sum_le f C Y η gut s y)

theorem model_lists_path_pair_statistic_le_read_length (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (nz : ℕ × (TameParameters.Offset C Y → ℕ)) :
    pairStatistic (modelListsPath f C Y η gut s nz) ≤
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η :=
  hypothetical_list_pair_statistic_le_read_length f C Y η gut s _

theorem full_arith_list_card_sum_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k C Y), (fullArithList f C Y η s n i).card) ≤ TameParameters.I C Y η := by
  calc
    _ ≤ ∑ i : Fin (k C Y),
        (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card := by
      exact sum_le_sum (fun i hi => card_plus_list_le f _ _ _ _ _ _ _ _)
    _ = ∑ t ∈ range (k C Y),
        (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val t).card :=
      Fin.sum_univ_eq_sum_range
        (fun t : ℕ => (shiftIncidences (words Y η)
          (TameParameters.LPrime C Y) s.val t).card) (k C Y)
    _ ≤ _ := sum_shift_incidences_le (words Y η) (range (k C Y))
      (TameParameters.LPrime C Y) s.val

theorem arith_list_subset_full (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    arithList f C Y η gut s n i ⊆ fullArithList f C Y η s n i := by
  unfold arithList
  rw [plus_list_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem full_arith_list_pair_statistic_le_read_length (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList f C Y η s n) ≤
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (plus_list_hits_le_read_length f (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _)
    (full_arith_list_card_sum_le f C Y η s n)

theorem arith_list_pair_statistic_le_read_length (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList f C Y η gut s n) ≤
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η :=
  (pairStatistic_mono (arith_list_subset_full f C Y η gut s n)).trans
    (full_arith_list_pair_statistic_le_read_length f C Y η s n)

theorem full_arith_list_hits_eq (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (TameParameters.J C Y η)) :
    let c := ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val
    ReadField.hits (fullArithList f C Y η s n) a =
      ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + TameParameters.LPrime C Y)).filter
        fun q => shift f q = coverIndex c.1 n + c.2).card := by
  let c := (cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (TameParameters.x0 C Y) (ell Y) := hc.2
  change ReadField.hits (fullArithList f C Y η s n) a =
    ((Ioc (coverIndex c.val.1 n)
      (coverIndex c.val.1 n + TameParameters.LPrime C Y)).filter
        fun q => shift f q = coverIndex c.val.1 n + c.val.2).card
  rw [← shifted_source_fiber_f_card]
  symm
  unfold ReadField.hits
  let sourceSet := (Icc 1 (TameParameters.LPrime C Y)).filter
    fun j => shift f (coverIndex c.val.1 n + j) = coverIndex c.val.1 n + c.val.2
  have ht (j : ℕ) (hj : j ∈ sourceSet) : sourceShift c.val.1 s.val j < k C Y :=
    (source_shift_lt (dilations_pos hd) (dilations_le hd)
      (mem_Icc.mp (mem_filter.mp hj).1).2 s.val).trans_le (Nat.le_succ _)
  apply card_bij (fun j hj => (⟨sourceShift c.val.1 s.val j, ht j hj⟩ : Fin (k C Y)))
  · intro j hj
    have hj' := mem_filter.mp hj
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_plus_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj'.1).1, (mem_Icc.mp hj'.1).2, rfl, hj'.2⟩
  · intro j hj j' hj' heq
    exact source_shift_injective (dilations_pos hd) s.val (congrArg Fin.val heq)
  · intro i hi
    have hraw := (mem_encode_list_iff _ a).mp (mem_filter.mp hi).2
    obtain ⟨_, _, _, _, j, hj1, hjL, htj, hland⟩ := mem_raw_plus_list_iff.mp hraw
    refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL⟩, hland⟩, ?_⟩
    exact Fin.ext htj

theorem full_arith_list_pair_statistic_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList f C Y η s n) ≤
      2 * ∑ d ∈ words Y η,
        (intervalCollisionCount_f f (coverIndex d n)
          (coverIndex d n + TameParameters.LPrime C Y) : ℝ) := by
  let F : ℕ × ℕ → ℝ := fun c =>
    (((Ioc (coverIndex c.1 n) (coverIndex c.1 n + TameParameters.LPrime C Y)).filter
      fun q => shift f q = coverIndex c.1 n + c.2).card : ℝ) *
    ((((Ioc (coverIndex c.1 n) (coverIndex c.1 n + TameParameters.LPrime C Y)).filter
      fun q => shift f q = coverIndex c.1 n + c.2).card : ℝ) - 1)
  have heq : pairStatistic (fullArithList f C Y η s n) =
      ∑ c ∈ cells (words Y η) (TameParameters.x0 C Y) (ell Y), F c := by
    calc
      _ = ∑ a : Fin (TameParameters.J C Y η),
          F ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val := by
        unfold pairStatistic
        apply sum_congr rfl
        intro a ha
        rw [full_arith_list_hits_eq]
      _ = _ := sum_cells_encoding (words Y η) (TameParameters.x0 C Y) (ell Y) F
  rw [heq]
  simp only [cells, sum_product, F]
  calc
    _ ≤ ∑ d ∈ words Y η,
        2 * (intervalCollisionCount_f f (coverIndex d n)
          (coverIndex d n + TameParameters.LPrime C Y) : ℝ) := by
      exact sum_le_sum (fun d hd => source_window_factorial_f_le f (coverIndex d n)
        (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y))
    _ = _ := (mul_sum _ _ _).symm

theorem model_coupling_mean_n_bounded (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (g : ℕ → ℝ) (R : ℝ)
    (hg0 : ∀ n, 0 ≤ g n) (hgR : ∀ n, g n ≤ R) :
    K.law.mean (fun nz => g nz.1) = ∑ n ∈ probe Y, sampleWeight Y s n * g n := by
  rw [K.law.mean_fst_bounded g R hg0 hgR]
  simp_rw [model_coupling_arith_image]
  exact tsum_eq_sum (fun n hn => by simp [sampleWeight, classSample, hn])

theorem model_field_ptwo_eq (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η gut K).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelListsPath f C Y η gut s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [model_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

#print axioms model_lists_path_pair_statistic_le_read_length
#print axioms arith_list_pair_statistic_le_read_length
#print axioms full_arith_list_pair_statistic_le
#print axioms model_field_ptwo_eq

end LambertDigits.Additive.Model.TameModel
