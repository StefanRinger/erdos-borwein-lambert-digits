import LambertDigits.MultiValue.Model.Exponential.RealSelection
import LambertDigits.Resonance.Geometry.Converse.ChartsGeometry

/-! # The real-size selected-card protocol over all cells

The construction orders full cards by real size. All geometrical
facts are proved from the displayed minimum-card selection. The existing
prefix protocol is generic in card types and opens every cell as soon
as it has no selected card left, including empty cells at time zero.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Resonance.Geometry.Converse
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

/-- The actual finite selection data. `members` contains precisely the
eligible typical member cards, while every other card is opened. -/
structure RealCellSelection where
  base : J → ℤ
  size : ∀ c, A c → ℝ
  label : ∀ c, A c → ℕ
  members : ∀ c, Finset (A c)
  H : ℕ
  k : ℝ
  L0 : ℝ
  blocks : ℕ
  k_pos : 0 < k
  L0_nonneg : 0 ≤ L0
  blocks_fit : (blocks : ℝ) * (k + L0) ≤ H
  threshold : J → ℝ

namespace RealCellSelection

variable {A} (S : RealCellSelection A)

def selected (c : J) : Finset (A c) :=
  realSelectedCards (S.members c) (S.size c) (S.label c) (S.base c) S.H
    S.k S.L0 S.blocks (S.threshold c)

def reserve (c : J) : Finset (A c) :=
  realKeptReserveCards (S.members c) (S.size c) (S.label c) (S.base c) S.H
    S.k S.L0 S.blocks (S.threshold c)

def cards : Finset (TowerCard A) := univ.sigma S.selected

def sizeOf (v : TowerCard A) : ℝ := S.size v.1 v.2

def ordered : List (TowerCard A) :=
  S.cards.toList.mergeSort (fun x y => decide (S.sizeOf y ≤ S.sizeOf x))

def opened (i : ℕ) : ∀ c, Finset (A c) := prefixOpenedCards S.ordered S.reserve i

@[simp] theorem mem_cards (v : TowerCard A) : v ∈ S.cards ↔ v.2 ∈ S.selected v.1 := by
  simp [cards]

@[simp] theorem mem_ordered (v : TowerCard A) : v ∈ S.ordered ↔ v.2 ∈ S.selected v.1 := by
  unfold ordered
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

theorem ordered_nodup : S.ordered.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr S.cards.nodup_toList

theorem ordered_length : S.ordered.length = ∑ c, (S.selected c).card := by
  change (S.cards.toList.mergeSort _).length = _
  rw [(List.mergeSort_perm _ _).length_eq, length_toList, cards, card_sigma]

theorem ordered_length_pivots : S.ordered.length =
    ∑ c, realCellPivotCount (S.members c) (S.size c) (S.base c) S.H
      S.k S.L0 S.blocks (S.threshold c) := by
  rw [S.ordered_length]
  apply sum_congr rfl
  intro c hc
  exact realSelectedCards_card _ _ _ _ _ _ _ _ _ S.k_pos.le S.L0_nonneg

theorem ordered_pairwise_le : S.ordered.Pairwise
    (fun x y => S.sizeOf y ≤ S.sizeOf x) := by
  unfold ordered
  simpa using List.pairwise_mergeSort
    (le := fun x y : TowerCard A => decide (S.sizeOf y ≤ S.sizeOf x))
    (fun x y z hxy hyz => by simpa using le_trans (by simpa using hyz) (by simpa using hxy))
    (fun x y => by simpa using le_total (S.sizeOf y) (S.sizeOf x))
    S.cards.toList

theorem selected_mem {c : J} {u : A c} (hu : u ∈ S.selected c) : u ∈ S.members c :=
  realSelectedCards_mem _ _ _ _ _ _ _ _ _ hu

theorem selected_size_bounds {c : J} {u : A c} (hu : u ∈ S.selected c) :
    (S.base c : ℝ) ≤ S.size c u ∧ S.size c u + S.k < (S.base c : ℝ) + S.H :=
  realSelectedCards_size_bounds _ _ _ _ _ _ _ _ _ S.k_pos.le S.L0_nonneg S.blocks_fit hu

theorem reserve_gap {c : J} {u v : A c} (hu : u ∈ S.selected c) (hv : v ∈ S.reserve c) :
    S.size c v < S.size c u - S.H :=
  realSelected_keptReserve_gap _ _ _ _ _ _ _ _ _ S.k_pos.le S.L0_nonneg hu hv

theorem selected_reserve_disjoint (c : J) : Disjoint (S.selected c) (S.reserve c) := by
  apply disjoint_left.mpr
  intro u hs hr
  have hgap := S.reserve_gap hs hr
  have hH : (0 : ℝ) ≤ S.H := Nat.cast_nonneg _
  linarith

theorem reserve_card_ge {c : J} (hc : (S.selected c).Nonempty) :
    S.threshold c ≤ ((S.reserve c).card : ℝ) :=
  realKeptReserveCards_card_ge _ _ _ _ _ _ _ _ _ hc

theorem reserve_mem {c : J} {u : A c} (hu : u ∈ S.reserve c) : u ∈ S.members c := by
  dsimp only [reserve, realKeptReserveCards] at hu
  split_ifs at hu with hsel
  · exact (mem_filter.mp hu).1
  · simp at hu

theorem reserve_size_bounds {c : J} {u : A c} (hu : u ∈ S.reserve c) :
    (S.base c : ℝ) - 2 * S.H ≤ S.size c u ∧ S.size c u < (S.base c : ℝ) + S.H := by
  dsimp only [reserve, realKeptReserveCards] at hu
  split_ifs at hu with hsel
  · have hh := (mem_filter.mp hu).2
    have hH : (0 : ℝ) ≤ S.H := Nat.cast_nonneg _
    exact ⟨hh.1, by linarith [hh.2]⟩
  · simp at hu

theorem opened_monotone {i j : ℕ} (hij : i ≤ j) (c : J) : S.opened i c ⊆ S.opened j c :=
  prefixOpenedCards_monotone _ _ hij c

/-- Correction  a completed cell is fully opened, independently of
where its former reserve lies in the global size order.
-/
theorem opened_eq_univ_of_no_remaining (i : ℕ) (c : J)
    (hcomplete : remainingSelected S.ordered i c = ∅) : S.opened i c = univ := by
  simp [opened, prefixOpenedCards, prefixClosedCards, hcomplete]

/-- Correction  every cell without a selected card is fully opened
from the beginning. No reserve from such a cell enters the hidden tail.
-/
theorem opened_eq_univ_of_selected_empty (i : ℕ) (c : J) (hc : S.selected c = ∅) :
    S.opened i c = univ := by
  apply S.opened_eq_univ_of_no_remaining
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hsel := (S.mem_ordered ⟨c, u⟩).mp
    (List.mem_of_mem_drop ((mem_remainingSelected _ _ _ _).mp hu))
  simpa only [hc, notMem_empty] using hsel

theorem current_not_opened (i : Fin S.ordered.length) :
    (S.ordered.get i).2 ∉ S.opened i (S.ordered.get i).1 :=
  LambertDigits.Resonance.Geometry.Converse.current_not_opened _ _ i.2 rfl

theorem earlier_opened (i j : Fin S.ordered.length) (hij : i.val < j.val) :
    (S.ordered.get i).2 ∈ S.opened j (S.ordered.get i).1 := by
  apply earlier_mem_opened _ _ S.ordered_nodup _ i.2 hij rfl
  intro c u hu hr
  exact disjoint_left.mp (S.selected_reserve_disjoint c) ((S.mem_ordered _).mp hu) hr

theorem free_card_ge (i : Fin S.ordered.length) :
    S.threshold (S.ordered.get i).1 ≤
      ((univ \ S.opened i (S.ordered.get i).1).card : ℝ) := by
  apply active_free_card_ge _ _ i.2 rfl
  exact S.reserve_card_ge ⟨_, (S.mem_ordered _).mp (S.ordered.get_mem i)⟩

theorem free_mem (i : ℕ) {c : J} {u : A c} (hu : u ∉ S.opened i c) : u ∈ S.members c := by
  have hclosed : u ∈ prefixClosedCards S.ordered S.reserve i c := by
    simpa only [opened, prefixOpenedCards, mem_sdiff, mem_univ, true_and, not_not] using hu
  by_cases hne : (remainingSelected S.ordered i c).Nonempty
  · rw [prefixClosedCards, if_pos hne] at hclosed
    rcases mem_union.mp hclosed with hs | hr
    · exact S.selected_mem ((S.mem_ordered _).mp
        (List.mem_of_mem_drop ((mem_remainingSelected _ _ _ _).mp hs)))
    · exact S.reserve_mem hr
  · simp [prefixClosedCards, hne] at hclosed

theorem free_size_bounds (i : ℕ) {c : J} {u : A c} (hu : u ∉ S.opened i c) :
    (S.base c : ℝ) - 2 * S.H ≤ S.size c u ∧ S.size c u < (S.base c : ℝ) + S.H := by
  have hclosed : u ∈ prefixClosedCards S.ordered S.reserve i c := by
    simpa only [opened, prefixOpenedCards, mem_sdiff, mem_univ, true_and, not_not] using hu
  by_cases hne : (remainingSelected S.ordered i c).Nonempty
  · rw [prefixClosedCards, if_pos hne] at hclosed
    rcases mem_union.mp hclosed with hs | hr
    · have hsel := (S.mem_ordered _).mp
        (List.mem_of_mem_drop ((mem_remainingSelected _ _ _ _).mp hs))
      have hh := S.selected_size_bounds hsel
      have hH : (0 : ℝ) ≤ S.H := Nat.cast_nonneg _
      have hk := S.k_pos
      constructor <;> linarith [hh.1, hh.2]
    · exact S.reserve_size_bounds hr
  · simp [prefixClosedCards, hne] at hclosed

section Rows

variable {D : Type*} [DecidableEq D] (owner : J → D)
  (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
  (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)

include hgrid hbase

theorem same_row_size_injective {x y : TowerCard A}
    (hx : x ∈ S.ordered) (hy : y ∈ S.ordered)
    (hrow : owner x.1 = owner y.1) (he : S.sizeOf x = S.sizeOf y) : x = y := by
  have hxs := (S.mem_ordered _).mp hx
  have hys := (S.mem_ordered _).mp hy
  have hxb := S.selected_size_bounds hxs
  have hyb := S.selected_size_bounds hys
  have hk := S.k_pos
  have hb : S.base x.1 = S.base y.1 := by
    rcases lt_trichotomy (S.base x.1) (S.base y.1) with hlt | heq | hgt
    · have hs : (S.base x.1 : ℝ) + S.H ≤ S.base y.1 := by
        exact_mod_cast paper_grid_cell_separation (hgrid x.1) (hgrid y.1) hlt
      change S.size x.1 x.2 = S.size y.1 y.2 at he
      linarith [hxb.1, hxb.2, hyb.1, hyb.2]
    · exact heq
    · have hs : (S.base y.1 : ℝ) + S.H ≤ S.base x.1 := by
        exact_mod_cast paper_grid_cell_separation (hgrid y.1) (hgrid x.1) hgt
      change S.size x.1 x.2 = S.size y.1 y.2 at he
      linarith [hxb.1, hxb.2, hyb.1, hyb.2]
  have hc := hbase x.1 y.1 hrow hb
  rcases x with ⟨c,u⟩
  rcases y with ⟨d,v⟩
  dsimp only at hc
  subst d
  congr 1
  exact realRawSelectedCards_size_injective (S.members c) (S.size c) (S.label c)
    (S.base c) S.k S.L0 S.blocks S.k_pos.le S.L0_nonneg
      (realSelectedCards_subset_raw _ _ _ _ _ _ _ _ _ hxs)
      (realSelectedCards_subset_raw _ _ _ _ _ _ _ _ _ hys) he

theorem selected_same_row_gap {x y : TowerCard A}
    (hx : x ∈ S.ordered) (hy : y ∈ S.ordered)
    (hrow : owner x.1 = owner y.1) (hlt : S.sizeOf y < S.sizeOf x) :
    S.sizeOf y + S.k < S.sizeOf x := by
  have hxs := (S.mem_ordered _).mp hx
  have hys := (S.mem_ordered _).mp hy
  have hxb := S.selected_size_bounds hxs
  have hyb := S.selected_size_bounds hys
  rcases lt_trichotomy (S.base y.1) (S.base x.1) with hltb | heqb | hgtb
  · have hs : (S.base y.1 : ℝ) + S.H ≤ S.base x.1 := by
      exact_mod_cast paper_grid_cell_separation (hgrid y.1) (hgrid x.1) hltb
    exact hyb.2.trans_le (hs.trans hxb.1)
  · have hc := hbase y.1 x.1 hrow.symm heqb
    rcases x with ⟨c,u⟩
    rcases y with ⟨d,v⟩
    dsimp only at hc
    subst d
    exact realSelectedCards_gap (S.members c) (S.size c) (S.label c) (S.base c) S.H
      S.k S.L0 S.blocks (S.threshold c) S.k_pos.le S.L0_nonneg hys hxs hlt
  · have hs : (S.base x.1 : ℝ) + S.H ≤ S.base y.1 := by
      exact_mod_cast paper_grid_cell_separation (hgrid x.1) (hgrid y.1) hgtb
    change S.size y.1 y.2 < S.size x.1 x.2 at hlt
    have hk := S.k_pos
    linarith [hxb.1, hxb.2, hyb.1, hyb.2]

theorem ordered_pairwise_row_gap : S.ordered.Pairwise
    (fun x y => owner x.1 = owner y.1 → S.sizeOf y + S.k < S.sizeOf x) := by
  have hp := S.ordered_pairwise_le.and S.ordered_nodup
  apply hp.imp_of_mem
  intro x y hx hy hxy hrow
  have hlt : S.sizeOf y < S.sizeOf x := lt_of_le_of_ne hxy.1 (fun he =>
    hxy.2 (S.same_row_size_injective owner hgrid hbase hx hy hrow he.symm))
  exact S.selected_same_row_gap owner hgrid hbase hx hy hrow hlt

theorem row_filter_pairwise (row : D) :
    (S.ordered.filter (fun v => owner v.1 = row)).Pairwise
      (fun x y => S.sizeOf y + S.k < S.sizeOf x) := by
  have hp := (S.ordered_pairwise_row_gap owner hgrid hbase).filter
    (fun v => decide (owner v.1 = row))
  apply hp.imp_of_mem
  intro x y hx hy hxy
  exact hxy ((of_decide_eq_true (List.mem_filter.mp hx).2).trans
    (of_decide_eq_true (List.mem_filter.mp hy).2).symm)

end Rows
end RealCellSelection

#print axioms RealCellSelection.ordered_length_pivots
#print axioms RealCellSelection.ordered_pairwise_row_gap
#print axioms RealCellSelection.opened_eq_univ_of_selected_empty
#print axioms RealCellSelection.free_card_ge
#print axioms RealCellSelection.free_size_bounds

end LambertDigits.MultiValue.Model.Exponential
