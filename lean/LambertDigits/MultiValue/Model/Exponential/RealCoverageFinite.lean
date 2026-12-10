import LambertDigits.MultiValue.Model.Exponential.RealSelection
import LambertDigits.Resonance.Geometry.Converse.CoverageFinite

/-! # Full-card coverage for the actual real-size selection

bottom and reserve events may retain the entire
card, including its nonpivot counts and typicality condition.

These counts use the same base sites, retained members and unchanged
heights. The removed sites may depend arbitrarily on the complete sample.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

variable {ι β Card : Type*} [DecidableEq ι] [DecidableEq β]

def cardOccupiedBottoms (S : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) : Finset β :=
  I.filter (fun i => ∃ j ∈ S, q j ∈ bottom i)

def cardEmptyBottoms (S : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) : Finset β :=
  I.filter (fun i => ¬∃ j ∈ S, q j ∈ bottom i)

def cardReserveSites (S : Finset ι) (q : ι → Card) (reserve : Set Card) : Finset ι :=
  S.filter (fun j => q j ∈ reserve)

def cardActivePivotCount (S : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) (τ : ℝ) : ℕ :=
  if τ ≤ ((cardReserveSites S q reserve).card : ℝ) then
    (cardOccupiedBottoms S q I bottom).card else 0

theorem card_occupied_add_empty (S : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) :
    (cardOccupiedBottoms S q I bottom).card + (cardEmptyBottoms S q I bottom).card = I.card :=
  card_filter_add_card_filter_not _

/-- One removed site can empty at most one of the disjoint bottoms. -/
theorem card_occupied_loss_le_removed (S M : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (cardOccupiedBottoms S q I bottom).card ≤
      (cardOccupiedBottoms M q I bottom).card + (S \ M).card := by
  let lost := cardOccupiedBottoms S q I bottom \ cardOccupiedBottoms M q I bottom
  have hw : ∀ i ∈ lost, ∃ j ∈ S \ M, q j ∈ bottom i := by
    intro i hi
    obtain ⟨hiS, hiM⟩ := mem_sdiff.mp hi
    obtain ⟨hiI, j, hjS, hji⟩ := mem_filter.mp hiS
    have hjM : j ∉ M := by
      intro hj
      exact hiM (mem_filter.mpr ⟨hiI, j, hj, hji⟩)
    exact ⟨j, mem_sdiff.mpr ⟨hjS, hjM⟩, hji⟩
  let f : ↥lost → ↥(S \ M) := fun i =>
    ⟨Classical.choose (hw i i.2), (Classical.choose_spec (hw i i.2)).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hiI := (mem_filter.mp (mem_sdiff.mp i.2).1).1
    have hjI := (mem_filter.mp (mem_sdiff.mp j.2).1).1
    have hdi := hdisjoint i hiI j hjI hne
    have hiq : q (f i : ι) ∈ bottom i := (Classical.choose_spec (hw i i.2)).2
    have hjq : q (f j : ι) ∈ bottom j := (Classical.choose_spec (hw j j.2)).2
    rw [hij] at hiq
    exact (Set.disjoint_left.mp hdi) hiq hjq
  have hcard : lost.card ≤ (S \ M).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hc := card_le_card_sdiff_add_card
    (s := cardOccupiedBottoms S q I bottom) (t := cardOccupiedBottoms M q I bottom)
  change (cardOccupiedBottoms S q I bottom).card ≤ lost.card + _ at hc
  omega

theorem card_reserve_loss_le_removed (S M : Finset ι) (q : ι → Card) (reserve : Set Card) :
    (cardReserveSites S q reserve).card ≤ (cardReserveSites M q reserve).card + (S \ M).card := by
  have hsub : cardReserveSites S q reserve ⊆ cardReserveSites M q reserve ∪ (S \ M) := by
    intro j hj
    obtain ⟨hjS, hjR⟩ := mem_filter.mp hj
    by_cases hjM : j ∈ M
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hjM, hjR⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hjS, hjM⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- The exact pointwise loss bound used before taking any expectation.
The sole denominator is the actual reserve threshold tau. -/
theorem card_bottom_reserve_coverage_pointwise
    (S M : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤ (cardActivePivotCount M q I bottom reserve τ : ℝ) +
      (cardEmptyBottoms S q I bottom).card +
      (I.card : ℝ) * (if ((cardReserveSites S q reserve).card : ℝ) < 2 * τ then 1 else 0) +
      (1 + (I.card : ℝ) / τ) * ((S \ M).card : ℝ) := by
  have hI : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hF : (0 : ℝ) ≤ (S \ M).card := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ cardActivePivotCount M q I bottom reserve τ := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ (cardEmptyBottoms S q I bottom).card := Nat.cast_nonneg _
  have hcoef : 0 ≤ 1 + (I.card : ℝ) / τ := by positivity
  by_cases hraw : ((cardReserveSites S q reserve).card : ℝ) < 2 * τ
  · rw [if_pos hraw]
    nlinarith [mul_nonneg hcoef hF]
  · rw [if_neg hraw, mul_zero, add_zero]
    by_cases hmask : τ < ((S \ M).card : ℝ)
    · have hfactor : (1 : ℝ) ≤ ((S \ M).card : ℝ) / τ :=
        (le_div_iff₀ hτ).mpr (by linarith)
      have hh := mul_le_mul_of_nonneg_left hfactor hI
      have heq : (I.card : ℝ) * (((S \ M).card : ℝ) / τ) =
          ((I.card : ℝ) / τ) * ((S \ M).card : ℝ) := by ring
      rw [heq] at hh
      nlinarith
    · have hr := card_reserve_loss_le_removed S M q reserve
      have hrR : ((cardReserveSites S q reserve).card : ℝ) ≤
          (cardReserveSites M q reserve).card + ((S \ M).card : ℝ) := by exact_mod_cast hr
      have hactive : τ ≤ ((cardReserveSites M q reserve).card : ℝ) := by linarith
      rw [cardActivePivotCount, if_pos hactive]
      have hc := card_occupied_loss_le_removed S M q I bottom hdisjoint
      have hcR : ((cardOccupiedBottoms S q I bottom).card : ℝ) ≤
          (cardOccupiedBottoms M q I bottom).card + ((S \ M).card : ℝ) := by exact_mod_cast hc
      have heR : ((cardOccupiedBottoms S q I bottom).card : ℝ) +
          (cardEmptyBottoms S q I bottom).card = I.card := by exact_mod_cast card_occupied_add_empty S q I bottom
      nlinarith [mul_nonneg (div_nonneg hI hτ.le) hF]

/-- The full-card events used for real-size selection include the exact
retained typicality predicate. Thus only arithmetic exclusions appear in
the removed-site loss.
-/
def typicalCardBottom (typical : Card → Prop) (size : Card → ℝ)
    (b k L : ℝ) (i : ℕ) : Set Card :=
  {c | typical c ∧ size c ∈ realBottom b k L i}

def typicalCardReserve (typical : Card → Prop) (size : Card → ℝ)
    (b H : ℝ) : Set Card :=
  {c | typical c ∧ size c ∈ Set.Ico (b - 2 * H) (b - H)}

theorem typicalCardBottom_disjoint (typical : Card → Prop) (size : Card → ℝ)
    {b k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (typicalCardBottom typical size b k L i)
      (typicalCardBottom typical size b k L j) := by
  apply Set.disjoint_left.mpr
  intro c hi hj
  exact Set.disjoint_left.mp (realBottom_disjoint hk hL hij) hi.2 hj.2

theorem cardOccupiedBottoms_eq_realOccupiedBottoms
    (M : Finset ι) (cards : ι → Card) (typical : Card → Prop) (size : Card → ℝ)
    (b k L : ℝ) (blocks : ℕ) :
    cardOccupiedBottoms M cards (range blocks) (typicalCardBottom typical size b k L) =
      realOccupiedBottoms (M.filter (fun j => typical (cards j)))
        (fun j => size (cards j)) b k L blocks := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiR, j, hjM, hjt, hjs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiR, ⟨j, mem_filter.mpr
      ⟨mem_filter.mpr ⟨hjM, hjt⟩, hjs⟩⟩⟩
  · intro hi
    obtain ⟨hiR, j, hj⟩ := mem_filter.mp hi
    obtain ⟨hjM, hjs⟩ := mem_filter.mp hj
    obtain ⟨hjM, hjt⟩ := mem_filter.mp hjM
    exact mem_filter.mpr ⟨hiR, j, hjM, hjt, hjs⟩

theorem cardReserveSites_eq_realReserveCards
    (M : Finset ι) (cards : ι → Card) (typical : Card → Prop) (size : Card → ℝ)
    (b H : ℝ) :
    cardReserveSites M cards (typicalCardReserve typical size b H) =
      realReserveCards (M.filter (fun j => typical (cards j)))
        (fun j => size (cards j)) b H := by
  ext j
  simp [cardReserveSites, realReserveCards, typicalCardReserve, and_assoc]

/-- The generic full-card count is exactly the number selected by the
real-size construction, with typical cards retained in the member set. -/
theorem cardActivePivotCount_eq_realCellPivotCount
    (M : Finset ι) (cards : ι → Card) (typical : Card → Prop) (size : Card → ℝ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) :
    cardActivePivotCount M cards (range blocks)
      (typicalCardBottom typical size b k L) (typicalCardReserve typical size b H) threshold =
      realCellPivotCount (M.filter (fun j => typical (cards j)))
        (fun j => size (cards j)) b H k L blocks threshold := by
  simp only [cardActivePivotCount, realCellPivotCount,
    cardReserveSites_eq_realReserveCards, cardOccupiedBottoms_eq_realOccupiedBottoms]

/-- Pointwise coverage for the actual half-open, real-size selection. Typicality is part of each reference event, not
charged again to the arithmetic membership mask.
-/
theorem real_typical_coverage_pointwise
    (S M : Finset ι) (cards : ι → Card) (typical : Card → Prop) (size : Card → ℝ)
    (b H k L : ℝ) (blocks : ℕ) {threshold : ℝ} (hthreshold : 0 < threshold)
    (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (blocks : ℝ) ≤
      (realCellPivotCount (M.filter (fun j => typical (cards j)))
        (fun j => size (cards j)) b H k L blocks threshold : ℝ) +
      (cardEmptyBottoms S cards (range blocks) (typicalCardBottom typical size b k L)).card +
      (blocks : ℝ) * (if ((cardReserveSites S cards
        (typicalCardReserve typical size b H)).card : ℝ) < 2 * threshold then 1 else 0) +
      (1 + (blocks : ℝ) / threshold) * ((S \ M).card : ℝ) := by
  simpa only [card_range, cardActivePivotCount_eq_realCellPivotCount] using
    card_bottom_reserve_coverage_pointwise S M cards (range blocks)
      (typicalCardBottom typical size b k L) (typicalCardReserve typical size b H)
      hthreshold (fun i _ j _ hij => typicalCardBottom_disjoint typical size hk hL hij)

#print axioms card_occupied_loss_le_removed
#print axioms cardActivePivotCount_eq_realCellPivotCount
#print axioms real_typical_coverage_pointwise

end LambertDigits.MultiValue.Model.Exponential
