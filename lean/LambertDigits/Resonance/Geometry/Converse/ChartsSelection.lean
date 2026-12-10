import LambertDigits.Resonance.Geometry.Converse.CoverageCoupling
import Mathlib.Data.Finset.Sort

/-!
# Actual selected cards: minimum height, then fixed auxiliary label

Repeated heights are permitted. The selected object is an actual card,
not merely its bottom number or an assumed count.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [DecidableEq ι]

def IsMinimumCard (T : Finset ι) (q : ι → ℤ) (label : ι → ℕ) (c : ι) : Prop :=
  c ∈ T ∧ (∀ d ∈ T, q c ≤ q d) ∧ (∀ d ∈ T, q d = q c → label c ≤ label d)

theorem exists_minimum_card (T : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (hT : T.Nonempty) : ∃ c, IsMinimumCard T q label c := by
  obtain ⟨c, hc, hmin⟩ := exists_min_image T q hT
  let U := T.filter (fun d => q d = q c)
  have hU : U.Nonempty := ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
  obtain ⟨d, hd, hlabel⟩ := exists_min_image U label hU
  obtain ⟨hdT, hdq⟩ := mem_filter.mp hd
  refine ⟨d, hdT, ?_, ?_⟩
  · intro e he
    rw [hdq]
    exact hmin e he
  · intro e he hq
    exact hlabel e (mem_filter.mpr ⟨he, hq.trans hdq⟩)

def minimumCard (T : Finset ι) (q : ι → ℤ) (label : ι → ℕ) (hT : T.Nonempty) : ι :=
  Classical.choose (exists_minimum_card T q label hT)

theorem minimumCard_spec (T : Finset ι) (q : ι → ℤ) (label : ι → ℕ) (hT : T.Nonempty) :
    IsMinimumCard T q label (minimumCard T q label hT) :=
  Classical.choose_spec (exists_minimum_card T q label hT)

theorem minimum_card_unique (T : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (hlabel : Set.InjOn label T) {c d : ι}
    (hc : IsMinimumCard T q label c) (hd : IsMinimumCard T q label d) : c = d := by
  have hq : q c = q d := le_antisymm (hc.2.1 d hd.1) (hd.2.1 c hc.1)
  apply hlabel hc.1 hd.1
  exact le_antisymm (hc.2.2 d hd.1 hq.symm) (hd.2.2 c hc.1 hq)

def bottomMembers (M : Finset ι) (q : ι → ℤ) (b : ℤ) (k L₀ i : ℕ) : Finset ι :=
  M.filter (fun c => q c ∈ paperBottom b k L₀ i)

def occupiedPaperBottoms (M : Finset ι) (q : ι → ℤ) (b : ℤ) (H k L₀ : ℕ) : Finset ℕ :=
  occupiedBottoms M q (range (H / (k + L₀))) (paperBottom b k L₀)

theorem bottomMembers_nonempty_of_occupied (M : Finset ι) (q : ι → ℤ)
    (b : ℤ) (H k L₀ : ℕ) {i : ℕ} (hi : i ∈ occupiedPaperBottoms M q b H k L₀) :
    (bottomMembers M q b k L₀ i).Nonempty := by
  obtain ⟨hi, c, hc, hcq⟩ := mem_filter.mp hi
  exact ⟨c, mem_filter.mpr ⟨hc, hcq⟩⟩

def bottomChoice (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (i : ↥(occupiedPaperBottoms M q b H k L₀)) : ι :=
  minimumCard (bottomMembers M q b k L₀ i) q label
    (bottomMembers_nonempty_of_occupied M q b H k L₀ i.2)

theorem bottomChoice_spec (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (i : ↥(occupiedPaperBottoms M q b H k L₀)) :
    IsMinimumCard (bottomMembers M q b k L₀ i) q label (bottomChoice M q label b H k L₀ i) :=
  minimumCard_spec _ _ _ _

theorem bottomChoice_mem (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (i : ↥(occupiedPaperBottoms M q b H k L₀)) :
    bottomChoice M q label b H k L₀ i ∈ M ∧
      q (bottomChoice M q label b H k L₀ i) ∈ paperBottom b k L₀ i :=
  mem_filter.mp (bottomChoice_spec M q label b H k L₀ i).1

theorem bottomChoice_injective (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) : Function.Injective (bottomChoice M q label b H k L₀) := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hi := (bottomChoice_mem M q label b H k L₀ i).2
  have hj := (bottomChoice_mem M q label b H k L₀ j).2
  rw [hij] at hi
  exact (disjoint_left.mp (paperBottom_disjoint b k L₀ i j hne)) hi hj

def rawSelectedCards (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) : Finset ι :=
  (occupiedPaperBottoms M q b H k L₀).attach.image (bottomChoice M q label b H k L₀)

def selectedCards (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) : Finset ι :=
  if τ ≤ ((reserveSites M q (paperReserve b H)).card : ℝ) then
    rawSelectedCards M q label b H k L₀ else ∅

theorem rawSelectedCards_card (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) :
    (rawSelectedCards M q label b H k L₀).card = (occupiedPaperBottoms M q b H k L₀).card := by
  unfold rawSelectedCards
  rw [card_image_of_injective _ (bottomChoice_injective M q label b H k L₀), card_attach]

/-- The coverage count is exactly the number of actual selected labelled cards. -/
theorem selectedCards_card (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    (selectedCards M q label b H k L₀ τ).card = paperCellPivotCount M q b H k L₀ τ := by
  unfold selectedCards paperCellPivotCount activePivotCount
  split_ifs
  · exact rawSelectedCards_card M q label b H k L₀
  · rfl

theorem rawSelectedCards_spec (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) {c : ι} (hc : c ∈ rawSelectedCards M q label b H k L₀) :
    ∃ i ∈ range (H / (k + L₀)), IsMinimumCard (bottomMembers M q b k L₀ i) q label c := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
  exact ⟨i, (mem_filter.mp i.2).1, bottomChoice_spec M q label b H k L₀ i⟩

theorem selectedCards_subset_raw (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    selectedCards M q label b H k L₀ τ ⊆ rawSelectedCards M q label b H k L₀ := by
  unfold selectedCards
  split_ifs
  · exact Subset.refl _
  · exact empty_subset _

theorem selectedCards_spec (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) {c : ι}
    (hc : c ∈ selectedCards M q label b H k L₀ τ) :
    ∃ i ∈ range (H / (k + L₀)), IsMinimumCard (bottomMembers M q b k L₀ i) q label c :=
  rawSelectedCards_spec M q label b H k L₀
    (selectedCards_subset_raw M q label b H k L₀ τ hc)

theorem paperBottom_gap {b : ℤ} {k L₀ i j : ℕ} (hij : i < j) {x y : ℤ}
    (hx : x ∈ paperBottom b k L₀ i) (hy : y ∈ paperBottom b k L₀ j) :
    x + (k : ℤ) + 1 ≤ y := by
  obtain ⟨hxlo, hxhi⟩ := mem_Ico.mp hx
  obtain ⟨hylo, hyhi⟩ := mem_Ico.mp hy
  have hgap : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
  have hmul := mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℤ) ≤ (k + L₀ : ℕ))
  push_cast at hxhi hylo hmul
  nlinarith

theorem paperBottom_upper_guard {b : ℤ} {H k L₀ i : ℕ}
    (hi : i ∈ range (H / (k + L₀))) {x : ℤ} (hx : x ∈ paperBottom b k L₀ i) :
    x + (k : ℤ) + 1 ≤ b + H := by
  have hi' := Nat.succ_le_of_lt (mem_range.mp hi)
  have hmul := (Nat.mul_le_mul_right (k + L₀) hi').trans (Nat.div_mul_le_self H (k + L₀))
  have hmulZ : ((i : ℤ) + 1) * (k + L₀ : ℕ) ≤ H := by exact_mod_cast hmul
  have hxhi := (mem_Ico.mp hx).2
  push_cast at hxhi hmulZ
  nlinarith

theorem rawSelectedCards_height_injective (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) : Set.InjOn q (rawSelectedCards M q label b H k L₀) := by
  intro c hc d hd hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
  have hij : i = j := by
    apply Subtype.ext
    by_contra hne
    have hci := (bottomChoice_mem M q label b H k L₀ i).2
    have hdj := (bottomChoice_mem M q label b H k L₀ j).2
    rw [hq] at hci
    exact (disjoint_left.mp (paperBottom_disjoint b k L₀ i j hne)) hci hdj
  rw [hij]

theorem selectedCards_gap (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) {c d : ι}
    (hc : c ∈ selectedCards M q label b H k L₀ τ)
    (hd : d ∈ selectedCards M q label b H k L₀ τ) (hcd : q c < q d) :
    q c + (k : ℤ) + 1 ≤ q d := by
  have hcraw := selectedCards_subset_raw M q label b H k L₀ τ hc
  have hdraw := selectedCards_subset_raw M q label b H k L₀ τ hd
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hcraw
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hdraw
  have hci := (bottomChoice_mem M q label b H k L₀ i).2
  have hdj := (bottomChoice_mem M q label b H k L₀ j).2
  have hij : (i : ℕ) < j := by
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hji
    · exact hij
    · have he : i = j := Subtype.ext hij
      rw [he] at hcd
      exact (lt_irrefl _ hcd).elim
    · have hrev := paperBottom_gap hji hdj hci
      have hk : (0 : ℤ) ≤ k := by positivity
      omega
  exact paperBottom_gap hij hci hdj

def keptReserveCards (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) : Finset ι :=
  if (selectedCards M q label b H k L₀ τ).Nonempty then reserveSites M q (paperReserve b H) else ∅

theorem keptReserveCards_card_ge (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ)
    (hselected : (selectedCards M q label b H k L₀ τ).Nonempty) :
    τ ≤ ((keptReserveCards M q label b H k L₀ τ).card : ℝ) := by
  have hactive : τ ≤ ((reserveSites M q (paperReserve b H)).card : ℝ) := by
    by_contra h
    simp only [selectedCards, if_neg h, Finset.not_nonempty_empty] at hselected
  simpa only [keptReserveCards, if_pos hselected] using hactive

theorem selected_keptReserve_gap (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) {c d : ι}
    (hc : c ∈ selectedCards M q label b H k L₀ τ)
    (hd : d ∈ keptReserveCards M q label b H k L₀ τ) :
    q d ≤ q c - H := by
  have hselected : (selectedCards M q label b H k L₀ τ).Nonempty := ⟨c, hc⟩
  rw [keptReserveCards, if_pos hselected] at hd
  have hdhi := (mem_Ico.mp (mem_filter.mp hd).2).2
  obtain ⟨i, hi, hcmin⟩ := selectedCards_spec M q label b H k L₀ τ hc
  have hclo := (mem_Ico.mp (mem_filter.mp hcmin.1).2).1
  have hi₀ : (0 : ℤ) ≤ (i : ℤ) * (k + L₀ : ℕ) := by positivity
  omega

/-- The actual selected-card order, by decreasing occupied bottom. -/
def rawSelectedList (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) : List ι :=
  ((occupiedPaperBottoms M q b H k L₀).attach.sort (· ≥ ·)).map
    (bottomChoice M q label b H k L₀)

def selectedList (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) : List ι :=
  if τ ≤ ((reserveSites M q (paperReserve b H)).card : ℝ) then
    rawSelectedList M q label b H k L₀ else []

theorem selectedList_toFinset (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    (selectedList M q label b H k L₀ τ).toFinset = selectedCards M q label b H k L₀ τ := by
  unfold selectedList selectedCards
  split_ifs
  · ext c
    simp only [rawSelectedList, rawSelectedCards, List.mem_toFinset, List.mem_map,
      mem_sort, mem_image]
  · rfl

theorem selectedList_length (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    (selectedList M q label b H k L₀ τ).length = paperCellPivotCount M q b H k L₀ τ := by
  unfold selectedList paperCellPivotCount activePivotCount
  split_ifs
  · simp only [rawSelectedList, List.length_map, length_sort, card_attach, occupiedPaperBottoms]
  · rfl

theorem rawSelectedList_pairwise_gap (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) :
    (rawSelectedList M q label b H k L₀).Pairwise (fun c d => q d + (k : ℤ) + 1 ≤ q c) := by
  unfold rawSelectedList
  apply List.pairwise_map.mpr
  apply ((occupiedPaperBottoms M q b H k L₀).attach.sortedGT_sort).pairwise.imp
  intro i j hij
  exact paperBottom_gap hij (bottomChoice_mem M q label b H k L₀ j).2
    (bottomChoice_mem M q label b H k L₀ i).2

theorem selectedList_pairwise_gap (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    (selectedList M q label b H k L₀ τ).Pairwise (fun c d => q d + (k : ℤ) + 1 ≤ q c) := by
  unfold selectedList
  split_ifs
  · exact rawSelectedList_pairwise_gap M q label b H k L₀
  · simp

/-- Cumulative separation along the actual ordered list; this supplies
the geometric-series premise for the lower selected cards. -/
theorem pairwise_gap_stride (q : ι → ℤ) (l : List ι) (k : ℕ)
    (hgap : l.Pairwise (fun c d => q d + (k : ℤ) + 1 ≤ q c))
    (h₀ : 0 < l.length) :
    ∀ n : ℕ, ∀ hn : n < l.length,
      q (l.get ⟨n, hn⟩) + ((k : ℤ) + 1) * n ≤ q (l.get ⟨0, h₀⟩) := by
  intro n
  induction n with
  | zero => intro hn; simp
  | succ n ih =>
    intro hn
    have hn' : n < l.length := by omega
    have hprev := ih hn'
    have hstep := hgap.rel_get_of_lt (a := ⟨n, hn'⟩) (b := ⟨n + 1, hn⟩)
      (show (⟨n, hn'⟩ : Fin l.length) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    push_cast
    nlinarith

theorem selectedList_stride (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ)
    (h₀ : 0 < (selectedList M q label b H k L₀ τ).length) :
    ∀ n : ℕ, ∀ hn : n < (selectedList M q label b H k L₀ τ).length,
      q ((selectedList M q label b H k L₀ τ).get ⟨n, hn⟩) + ((k : ℤ) + 1) * n ≤
        q ((selectedList M q label b H k L₀ τ).get ⟨0, h₀⟩) :=
  pairwise_gap_stride q _ k (selectedList_pairwise_gap M q label b H k L₀ τ) h₀

#print axioms selectedCards_card
#print axioms selectedCards_spec
#print axioms selectedCards_gap
#print axioms selected_keptReserve_gap
#print axioms selectedList_stride

end LambertDigits.Resonance.Geometry.Converse
