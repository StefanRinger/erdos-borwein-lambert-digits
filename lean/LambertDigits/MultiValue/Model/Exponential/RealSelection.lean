import LambertDigits.Resonance.Geometry.Converse.ChartsSelection

/-! # Selecting full cards by real size

The construction selects the least real size in each occupied
half-open bottom, breaking ties by labels attached to card values. This
construction never orders by the integral pivot height. A cell without
selected cards retains no reserve.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Resonance.Geometry.Converse
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

/-- The selected card has minimum real size, with a fixed auxiliary label
used only to distinguish equal full-card values. -/
def IsMinimumRealCard (T : Finset ι) (size : ι → ℝ) (label : ι → ℕ) (c : ι) : Prop :=
  c ∈ T ∧ (∀ d ∈ T, size c ≤ size d) ∧
    (∀ d ∈ T, size d = size c → label c ≤ label d)

theorem exists_minimum_real_card (T : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (hT : T.Nonempty) : ∃ c, IsMinimumRealCard T size label c := by
  obtain ⟨c, hc, hmin⟩ := exists_min_image T size hT
  let U := T.filter (fun d => size d = size c)
  have hU : U.Nonempty := ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
  obtain ⟨d, hd, hlabel⟩ := exists_min_image U label hU
  obtain ⟨hdT, hds⟩ := mem_filter.mp hd
  refine ⟨d, hdT, ?_, ?_⟩
  · intro e he
    rw [hds]
    exact hmin e he
  · intro e he hs
    exact hlabel e (mem_filter.mpr ⟨he, hs.trans hds⟩)

def minimumRealCard (T : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (hT : T.Nonempty) : ι :=
  Classical.choose (exists_minimum_real_card T size label hT)

theorem minimumRealCard_spec (T : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (hT : T.Nonempty) : IsMinimumRealCard T size label (minimumRealCard T size label hT) :=
  Classical.choose_spec (exists_minimum_real_card T size label hT)

theorem minimum_real_card_unique (T : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (hlabel : Set.InjOn label T) {c d : ι}
    (hc : IsMinimumRealCard T size label c) (hd : IsMinimumRealCard T size label d) : c = d := by
  have hs : size c = size d := le_antisymm (hc.2.1 d hd.1) (hd.2.1 c hc.1)
  exact hlabel hc.1 hd.1 (le_antisymm (hc.2.2 d hd.1 hs.symm) (hd.2.2 c hc.1 hs))

/-- The bottom has the corrected left-closed, right-open convention. -/
def realBottom (b k L : ℝ) (i : ℕ) : Set ℝ :=
  Set.Ico (b + (i : ℝ) * (k + L)) (b + (i : ℝ) * (k + L) + L)

def realBottomMembers (M : Finset ι) (size : ι → ℝ) (b k L : ℝ) (i : ℕ) : Finset ι :=
  M.filter (fun c => size c ∈ realBottom b k L i)

def realOccupiedBottoms (M : Finset ι) (size : ι → ℝ)
    (b k L : ℝ) (blocks : ℕ) : Finset ℕ :=
  (range blocks).filter (fun i => (realBottomMembers M size b k L i).Nonempty)

/-- Distinct bottoms have a strict gap greater than the requested real
spacing. The proof uses the half-open upper endpoint. -/
theorem realBottom_gap {b k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    {i j : ℕ} (hij : i < j) {x y : ℝ}
    (hx : x ∈ realBottom b k L i) (hy : y ∈ realBottom b k L j) :
    x + k < y := by
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have hmul := mul_le_mul_of_nonneg_right hij' (add_nonneg hk hL)
  obtain ⟨hxlo, hxhi⟩ := hx
  obtain ⟨hylo, hyhi⟩ := hy
  nlinarith

theorem realBottom_disjoint {b k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (realBottom b k L i) (realBottom b k L j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := realBottom_gap hk hL h hi hj
    linarith
  · have := realBottom_gap hk hL h hj hi
    linarith

/-- A bottom among the full blocks ends strictly below the upper cell
edge by the selected spacing. -/
theorem realBottom_upper_guard {b H k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    {blocks i : ℕ} (hfit : (blocks : ℝ) * (k + L) ≤ H) (hi : i ∈ range blocks)
    {x : ℝ} (hx : x ∈ realBottom b k L i) : x + k < b + H := by
  have hi' : (i : ℝ) + 1 ≤ blocks := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have hmul := (mul_le_mul_of_nonneg_right hi' (add_nonneg hk hL)).trans hfit
  have hxhi := hx.2
  nlinarith

def realBottomChoice (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (i : ↥(realOccupiedBottoms M size b k L blocks)) : ι :=
  minimumRealCard (realBottomMembers M size b k L i) size label (mem_filter.mp i.2).2

theorem realBottomChoice_spec (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (i : ↥(realOccupiedBottoms M size b k L blocks)) :
    IsMinimumRealCard (realBottomMembers M size b k L i) size label
      (realBottomChoice M size label b k L blocks i) := minimumRealCard_spec _ _ _ _

theorem realBottomChoice_mem (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (i : ↥(realOccupiedBottoms M size b k L blocks)) :
    realBottomChoice M size label b k L blocks i ∈ M ∧
      size (realBottomChoice M size label b k L blocks i) ∈ realBottom b k L i :=
  mem_filter.mp (realBottomChoice_spec M size label b k L blocks i).1

theorem realBottomChoice_injective (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Function.Injective (realBottomChoice M size label b k L blocks) := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hi := (realBottomChoice_mem M size label b k L blocks i).2
  have hj := (realBottomChoice_mem M size label b k L blocks j).2
  rw [hij] at hi
  exact Set.disjoint_left.mp (realBottom_disjoint hk hL hne) hi hj

def realRawSelectedCards (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) : Finset ι :=
  (realOccupiedBottoms M size b k L blocks).attach.image
    (realBottomChoice M size label b k L blocks)

def realReserveCards (M : Finset ι) (size : ι → ℝ) (b H : ℝ) : Finset ι :=
  M.filter (fun c => size c ∈ Set.Ico (b - 2 * H) (b - H))

def realSelectedCards (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) : Finset ι :=
  if threshold ≤ ((realReserveCards M size b H).card : ℝ) then
    realRawSelectedCards M size label b k L blocks else ∅

def realCellPivotCount (M : Finset ι) (size : ι → ℝ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) : ℕ :=
  if threshold ≤ ((realReserveCards M size b H).card : ℝ) then
    (realOccupiedBottoms M size b k L blocks).card else 0

theorem realRawSelectedCards_card (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (realRawSelectedCards M size label b k L blocks).card =
      (realOccupiedBottoms M size b k L blocks).card := by
  unfold realRawSelectedCards
  rw [card_image_of_injective _ (realBottomChoice_injective M size label b k L blocks hk hL),
    card_attach]

theorem realSelectedCards_card (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (realSelectedCards M size label b H k L blocks threshold).card =
      realCellPivotCount M size b H k L blocks threshold := by
  unfold realSelectedCards realCellPivotCount
  split_ifs
  · exact realRawSelectedCards_card M size label b k L blocks hk hL
  · rfl

theorem realSelectedCards_subset_raw (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) :
    realSelectedCards M size label b H k L blocks threshold ⊆
      realRawSelectedCards M size label b k L blocks := by
  unfold realSelectedCards
  split_ifs
  · exact Subset.refl _
  · exact empty_subset _

theorem realSelectedCards_spec (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) {c : ι}
    (hc : c ∈ realSelectedCards M size label b H k L blocks threshold) :
    ∃ i ∈ range blocks, IsMinimumRealCard (realBottomMembers M size b k L i) size label c := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp
    (realSelectedCards_subset_raw M size label b H k L blocks threshold hc)
  exact ⟨i, (mem_filter.mp i.2).1, realBottomChoice_spec M size label b k L blocks i⟩

theorem realSelectedCards_mem (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) {c : ι}
    (hc : c ∈ realSelectedCards M size label b H k L blocks threshold) : c ∈ M := by
  obtain ⟨i, hi, hcmin⟩ := realSelectedCards_spec M size label b H k L blocks threshold hc
  exact (mem_filter.mp hcmin.1).1

theorem realRawSelectedCards_size_injective (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b k L : ℝ) (blocks : ℕ) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Set.InjOn size (realRawSelectedCards M size label b k L blocks) := by
  intro c hc d hd hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
  have hij : i = j := by
    apply Subtype.ext
    by_contra hne
    have hi := (realBottomChoice_mem M size label b k L blocks i).2
    have hj := (realBottomChoice_mem M size label b k L blocks j).2
    rw [hs] at hi
    exact Set.disjoint_left.mp (realBottom_disjoint hk hL hne) hi hj
  rw [hij]

theorem realSelectedCards_gap (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L)
    {c d : ι} (hc : c ∈ realSelectedCards M size label b H k L blocks threshold)
    (hd : d ∈ realSelectedCards M size label b H k L blocks threshold)
    (hcd : size c < size d) : size c + k < size d := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp
    (realSelectedCards_subset_raw M size label b H k L blocks threshold hc)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp
    (realSelectedCards_subset_raw M size label b H k L blocks threshold hd)
  have hci := (realBottomChoice_mem M size label b k L blocks i).2
  have hdj := (realBottomChoice_mem M size label b k L blocks j).2
  have hij : (i : ℕ) < j := by
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hji
    · exact hij
    · have he : i = j := Subtype.ext hij
      rw [he] at hcd
      exact (lt_irrefl _ hcd).elim
    · have hrev := realBottom_gap hk hL hji hdj hci
      linarith
  exact realBottom_gap hk hL hij hci hdj

theorem realSelectedCards_size_bounds (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hfit : (blocks : ℝ) * (k + L) ≤ H) {c : ι}
    (hc : c ∈ realSelectedCards M size label b H k L blocks threshold) :
    b ≤ size c ∧ size c + k < b + H := by
  obtain ⟨i, hi, hcmin⟩ := realSelectedCards_spec M size label b H k L blocks threshold hc
  have hcb := (mem_filter.mp hcmin.1).2
  refine ⟨?_, realBottom_upper_guard hk hL hfit hi hcb⟩
  have hlo := hcb.1
  have hi₀ := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (add_nonneg hk hL)
  linarith

/-- Correction  a cell that contributes no selected card keeps no
reserve hidden. Its cards are all opened at the first step.
-/
def realKeptReserveCards (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) : Finset ι :=
  if (realSelectedCards M size label b H k L blocks threshold).Nonempty then
    realReserveCards M size b H else ∅

theorem realKeptReserveCards_card_ge (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ)
    (hselected : (realSelectedCards M size label b H k L blocks threshold).Nonempty) :
    threshold ≤ ((realKeptReserveCards M size label b H k L blocks threshold).card : ℝ) := by
  have hactive : threshold ≤ ((realReserveCards M size b H).card : ℝ) := by
    by_contra h
    simp only [realSelectedCards, if_neg h, Finset.not_nonempty_empty] at hselected
  simpa only [realKeptReserveCards, if_pos hselected] using hactive

theorem realSelected_keptReserve_gap (M : Finset ι) (size : ι → ℝ) (label : ι → ℕ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L)
    {c d : ι} (hc : c ∈ realSelectedCards M size label b H k L blocks threshold)
    (hd : d ∈ realKeptReserveCards M size label b H k L blocks threshold) :
    size d < size c - H := by
  have hselected : (realSelectedCards M size label b H k L blocks threshold).Nonempty := ⟨c, hc⟩
  rw [realKeptReserveCards, if_pos hselected] at hd
  have hdhi := (mem_filter.mp hd).2.2
  obtain ⟨i, hi, hcmin⟩ := realSelectedCards_spec M size label b H k L blocks threshold hc
  have hclo := (mem_filter.mp hcmin.1).2.1
  have hi₀ := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (add_nonneg hk hL)
  linarith

#print axioms realSelectedCards_card
#print axioms realSelectedCards_gap
#print axioms realSelectedCards_size_bounds
#print axioms realSelected_keptReserve_gap

end LambertDigits.MultiValue.Model.Exponential
