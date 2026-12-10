import LambertDigits.Resonance.SplitProduct
import LambertDigits.Resonance.CoverageSites
import LambertDigits.Resonance.CoverageHits

/-! # Selecting a visible total on each occupied bottom -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

abbrev Position (J : ℕ) := ↥(Ioc 0 J)

def central (D : Parameters) (o : Option ℕ) : Prop :=
  ∃ z : ℕ, o = some z ∧ |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b)

theorem central_iff {D : Parameters} {ι : Type*} (x : Source ι) (i : ι) :
    central D (shape D x i) ↔ Eligible D x i := by
  constructor
  · rintro ⟨z, hz, h⟩
    have he : total (vector x i) = z := (visible_eq.mp hz).1
    rw [← he] at hz h
    exact ⟨hz, h⟩
  · exact fun h => ⟨_, h⟩

variable {J R : ℕ} (P : Grid) (D : Parameters)
  (s d : ℕ) (W : Position J → PaperRestRecord 2 R) (center : Fin 2 → ℤ)
  (x : Position J → Option ℕ)

def outsideSum (w : PaperRestRecord 2 R) : ℤ :=
  (w.outsideClassCount 0 : ℤ) + w.outsideClassCount 1

def height (j : Position J) : ℝ :=
  cardSize P.t P.r (outsideSum (W j)) j ((x j).getD 0)

def pool (u : ℤ) : Finset (Position J) :=
  (P.members s d u W center).filter fun j => central D (x j)

/-- Zero reserve threshold keeps exactly the raw choices. -/
def chosen (u : ℤ) : Finset (Position J) :=
  realSelectedCards (pool P D s d W center x u) (height P W x) Subtype.val
    (P.b u) P.H P.k P.width P.blocks 0

def row (L : ℕ) : Finset (Position J) :=
  (P.cells L).biUnion (chosen P D s d W center x)

theorem chosen_mem {u : ℤ} {j : Position J} (hj : j ∈ chosen P D s d W center x u) :
    j ∈ P.members s d u W center ∧ central D (x j) :=
  mem_filter.mp (realSelectedCards_mem _ _ _ _ _ _ _ _ _ hj)

theorem mem_row {L : ℕ} {j : Position J} (hj : j ∈ row P D s d W center x L) :
    RoughAt R (ceilIndex d s + (j : ℕ)) ∧ Clean (W j) d ∧ central D (x j) := by
  obtain ⟨u, _, hj⟩ := mem_biUnion.mp hj
  obtain ⟨hm, he⟩ := chosen_mem P D s d W center x hj
  exact ⟨(mem_filter.mp (P.members_base hm)).2, (mem_filter.mp hm).2.1, he⟩

theorem row_card (h : P.Valid) (L : ℕ) :
    (row P D s d W center x L).card = ∑ u ∈ P.cells L,
      (realOccupiedBottoms (pool P D s d W center x u) (height P W x)
        (P.b u) P.k P.width P.blocks).card := by
  have hd : (P.cells L : Set ℤ).PairwiseDisjoint (chosen P D s d W center x) := by
    intro u _ v _ huv
    refine (P.window_disjoint h.hH J huv).mono ?_ ?_ <;>
      exact fun j hj => (mem_filter.mp (P.members_base (chosen_mem P D s d W center x hj).1)).1
  rw [row, card_biUnion hd]
  apply sum_congr rfl
  intro u _
  rw [chosen, realSelectedCards_card _ _ _ _ _ _ _ _ _ h.hk.le P.width_nonneg,
    realCellPivotCount, ite_eq_left (Nat.cast_nonneg _)]

theorem chosen_bounds (h : P.Valid) {u : ℤ} {j : Position J}
    (hj : j ∈ chosen P D s d W center x u) :
    P.b u ≤ height P W x j ∧ height P W x j + P.k < P.b u + P.H :=
  realSelectedCards_size_bounds _ _ _ _ _ _ _ _ _ h.hk.le P.width_nonneg
    (P.blocks_le h) hj

theorem row_bounds (h : P.Valid) {L : ℕ} {j : Position J}
    (hj : j ∈ row P D s d W center x L) :
    -(P.r : ℝ) * L + 2 * P.guard ≤ height P W x j ∧ height P W x j < -P.guard := by
  obtain ⟨u, hu, hmem⟩ := mem_biUnion.mp hj
  obtain ⟨hl, hr⟩ := chosen_bounds P D s d W center x h hmem
  obtain ⟨ha, hb⟩ := P.cell_bounds h hu
  exact ⟨ha.trans hl, by linarith [h.hk, Nat.cast_nonneg (α := ℝ) P.H]⟩

theorem row_gap (h : P.Valid) {L : ℕ} {i j : Position J}
    (hi : i ∈ row P D s d W center x L) (hj : j ∈ row P D s d W center x L)
    (hij : i ≠ j) :
    height P W x i + P.k < height P W x j ∨ height P W x j + P.k < height P W x i := by
  obtain ⟨u, _, hu⟩ := mem_biUnion.mp hi
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp hj
  have hb : ∀ a b : ℤ, a < b → P.b a + P.H ≤ P.b b := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    simpa only [Grid.b, gridCellLower, mul_add, mul_one] using
      mul_le_mul_of_nonneg_left hab' (Nat.cast_nonneg P.H)
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact Or.inl (((chosen_bounds P D s d W center x h hu).2.trans_le
      (hb u v huv)).trans_le (chosen_bounds P D s d W center x h hv).1)
  · rcases lt_trichotomy (height P W x i) (height P W x j) with hlt | he | hgt
    · exact Or.inl (realSelectedCards_gap _ _ _ _ _ _ _ _ _ h.hk.le P.width_nonneg hu hv hlt)
    · exact False.elim (hij (realRawSelectedCards_size_injective _ _ _ _ _ _ _ h.hk.le
        P.width_nonneg (realSelectedCards_subset_raw _ _ _ _ _ _ _ _ _ hu)
          (realSelectedCards_subset_raw _ _ _ _ _ _ _ _ _ hv) he))
    · exact Or.inr (realSelectedCards_gap _ _ _ _ _ _ _ _ _ h.hk.le P.width_nonneg hv hu hgt)
  · exact Or.inr (((chosen_bounds P D s d W center x h hv).2.trans_le
      (hb v u hvu)).trans_le (chosen_bounds P D s d W center x h hu).1)

end LambertDigits.Resonance.Lattice.SplitPoisson
