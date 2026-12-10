import LambertDigits.Resonance.Geometry.Converse.ChartsGeometry

/-!
# One actual selected-card protocol across all dilations

All selected individual cards are ordered together by decreasing height.
Equal heights in distinct rows remain distinct cards.  The strict k+1
separation is asserted only within a single row, where the actual grid
and bottom construction prove it.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

structure CellSelection where
  base : J → ℤ
  height : ∀ c, A c → ℤ
  label : ∀ c, A c → ℕ
  H : ℕ
  k : ℕ
  L0 : ℕ
  threshold : J → ℝ

namespace CellSelection

variable {A} (S : CellSelection A)

def selected (c : J) : Finset (A c) :=
  selectedCards univ (S.height c) (S.label c) (S.base c) S.H S.k S.L0 (S.threshold c)

def reserve (c : J) : Finset (A c) :=
  keptReserveCards univ (S.height c) (S.label c) (S.base c) S.H S.k S.L0 (S.threshold c)

def cards : Finset (TowerCard A) := univ.sigma S.selected

def heightOf (v : TowerCard A) : ℤ := S.height v.1 v.2

def ordered : List (TowerCard A) :=
  S.cards.toList.mergeSort (fun x y => decide (S.heightOf y ≤ S.heightOf x))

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
    ∑ c, paperCellPivotCount (univ : Finset (A c)) (S.height c) (S.base c)
      S.H S.k S.L0 (S.threshold c) := by
  rw [S.ordered_length]
  apply sum_congr rfl
  intro c hc
  exact selectedCards_card _ _ _ _ _ _ _ _

theorem ordered_pairwise_le : S.ordered.Pairwise
    (fun x y => S.heightOf y ≤ S.heightOf x) := by
  unfold ordered
  simpa using List.pairwise_mergeSort
    (le := fun x y : TowerCard A => decide (S.heightOf y ≤ S.heightOf x))
    (fun x y z hxy hyz => by simpa using le_trans (by simpa using hyz) (by simpa using hxy))
    (fun x y => by simpa using le_total (S.heightOf y) (S.heightOf x))
    S.cards.toList

theorem selected_height_bounds {c : J} {u : A c} (hu : u ∈ S.selected c) :
    S.base c ≤ S.height c u ∧ S.height c u + (S.k : ℤ) + 1 ≤ S.base c + S.H :=
  selectedCards_height_bounds _ _ _ _ _ _ _ _ hu

theorem selected_reserve_disjoint (c : J) : Disjoint (S.selected c) (S.reserve c) :=
  selectedCards_disjoint_reserve _ _ _ _ _ _ _ _

theorem reserve_gap {c : J} {u v : A c} (hu : u ∈ S.selected c) (hv : v ∈ S.reserve c) :
    S.height c v ≤ S.height c u - S.H :=
  selected_keptReserve_gap _ _ _ _ _ _ _ _ hu hv

theorem reserve_card_ge {c : J} (hc : (S.selected c).Nonempty) :
    S.threshold c ≤ ((S.reserve c).card : ℝ) :=
  keptReserveCards_card_ge _ _ _ _ _ _ _ _ hc

theorem reserve_height_bounds {c : J} {u : A c} (hu : u ∈ S.reserve c) :
    S.base c - 2 * S.H ≤ S.height c u ∧ S.height c u ≤ S.base c + S.H := by
  dsimp only [reserve, keptReserveCards] at hu
  split_ifs at hu with hsel
  · have hh := mem_Ico.mp (mem_filter.mp hu).2
    have hH : (0 : ℤ) ≤ S.H := by positivity
    exact ⟨hh.1, by omega⟩
  · simp at hu

theorem opened_monotone {i j : ℕ} (hij : i ≤ j) (c : J) : S.opened i c ⊆ S.opened j c :=
  prefixOpenedCards_monotone _ _ hij c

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

theorem free_height_bounds (i : ℕ) {c : J} {u : A c} (hu : u ∉ S.opened i c) :
    S.base c - 2 * S.H ≤ S.height c u ∧ S.height c u ≤ S.base c + S.H := by
  have hclosed : u ∈ prefixClosedCards S.ordered S.reserve i c := by
    simpa only [opened, prefixOpenedCards, mem_sdiff, mem_univ, true_and, not_not] using hu
  by_cases hne : (remainingSelected S.ordered i c).Nonempty
  · rw [prefixClosedCards, if_pos hne] at hclosed
    rcases mem_union.mp hclosed with hs | hr
    · have hsel := (S.mem_ordered _).mp
        (List.mem_of_mem_drop ((mem_remainingSelected _ _ _ _).mp hs))
      have hh := S.selected_height_bounds hsel
      dsimp only at hh
      have hH : (0 : ℤ) ≤ S.H := by positivity
      have hk : (0 : ℤ) ≤ S.k := by positivity
      omega
    · exact S.reserve_height_bounds hr
  · simp [prefixClosedCards, hne] at hclosed

section Rows

variable {D : Type*} [DecidableEq D] (owner : J → D)
  (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
  (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)

include hgrid hbase

theorem same_row_height_injective {x y : TowerCard A}
    (hx : x ∈ S.ordered) (hy : y ∈ S.ordered)
    (hrow : owner x.1 = owner y.1) (he : S.heightOf x = S.heightOf y) : x = y := by
  have hxs := (S.mem_ordered _).mp hx
  have hys := (S.mem_ordered _).mp hy
  have hxb := S.selected_height_bounds hxs
  have hyb := S.selected_height_bounds hys
  have hb : S.base x.1 = S.base y.1 := by
    rcases lt_trichotomy (S.base x.1) (S.base y.1) with hlt | heq | hgt
    · have hs := paper_grid_cell_separation (hgrid x.1) (hgrid y.1) hlt
      change S.height x.1 x.2 = S.height y.1 y.2 at he
      have hk : (0 : ℤ) ≤ S.k := by positivity
      omega
    · exact heq
    · have hs := paper_grid_cell_separation (hgrid y.1) (hgrid x.1) hgt
      change S.height x.1 x.2 = S.height y.1 y.2 at he
      have hk : (0 : ℤ) ≤ S.k := by positivity
      omega
  have hc := hbase x.1 y.1 hrow hb
  rcases x with ⟨c,u⟩
  rcases y with ⟨d,v⟩
  dsimp only at hc
  subst d
  congr 1
  exact rawSelectedCards_height_injective univ (S.height c) (S.label c) (S.base c)
    S.H S.k S.L0 (selectedCards_subset_raw _ _ _ _ _ _ _ _ hxs)
      (selectedCards_subset_raw _ _ _ _ _ _ _ _ hys) he

set_option maxHeartbeats 800000 in
theorem selected_same_row_gap {x y : TowerCard A}
    (hx : x ∈ S.ordered) (hy : y ∈ S.ordered)
    (hrow : owner x.1 = owner y.1) (hlt : S.heightOf y < S.heightOf x) :
    S.heightOf y + (S.k : ℤ) + 1 ≤ S.heightOf x := by
  have hxs := (S.mem_ordered _).mp hx
  have hys := (S.mem_ordered _).mp hy
  have hxb := S.selected_height_bounds hxs
  have hyb := S.selected_height_bounds hys
  rcases lt_trichotomy (S.base y.1) (S.base x.1) with hltb | heqb | hgtb
  · have hs := paper_grid_cell_separation (hgrid y.1) (hgrid x.1) hltb
    exact hyb.2.trans (hs.trans hxb.1)
  · have hc := hbase y.1 x.1 hrow.symm heqb
    rcases x with ⟨c,u⟩
    rcases y with ⟨d,v⟩
    dsimp only at hc
    subst d
    exact selectedCards_gap univ (S.height c) (S.label c) (S.base c)
      S.H S.k S.L0 (S.threshold c) hys hxs hlt
  · have hs := paper_grid_cell_separation (hgrid x.1) (hgrid y.1) hgtb
    change S.height y.1 y.2 < S.height x.1 x.2 at hlt
    have hk : (0 : ℤ) ≤ S.k := by positivity
    omega

theorem ordered_pairwise_row_gap : S.ordered.Pairwise
    (fun x y => owner x.1 = owner y.1 → S.heightOf y + (S.k : ℤ) + 1 ≤ S.heightOf x) := by
  have hp := S.ordered_pairwise_le.and S.ordered_nodup
  apply hp.imp_of_mem
  intro x y hx hy hxy hrow
  have hlt : S.heightOf y < S.heightOf x := lt_of_le_of_ne hxy.1 (fun he =>
    hxy.2 (S.same_row_height_injective owner hgrid hbase hx hy hrow he.symm))
  exact S.selected_same_row_gap owner hgrid hbase hx hy hrow hlt

theorem row_filter_pairwise (row : D) :
    (S.ordered.filter (fun v => owner v.1 = row)).Pairwise
      (fun x y => S.heightOf y + (S.k : ℤ) + 1 ≤ S.heightOf x) := by
  have hp := (S.ordered_pairwise_row_gap owner hgrid hbase).filter
    (fun v => decide (owner v.1 = row))
  apply hp.imp_of_mem
  intro x y hx hy hxy
  exact hxy ((of_decide_eq_true (List.mem_filter.mp hx).2).trans
    (of_decide_eq_true (List.mem_filter.mp hy).2).symm)

end Rows

end CellSelection

#print axioms CellSelection.ordered_length_pivots
#print axioms CellSelection.ordered_pairwise_row_gap
#print axioms CellSelection.free_card_ge

end LambertDigits.Resonance.Geometry.Converse
