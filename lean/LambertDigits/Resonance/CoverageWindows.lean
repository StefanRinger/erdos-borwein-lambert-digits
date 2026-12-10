import LambertDigits.Resonance.CoverageGrid
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths

/-! # Lengths and rough counts of complete lattice windows -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer

variable (P : Grid)

def start (u : ℤ) : ℕ := (cellWindowStart P.r P.M 0 P.H u).toNat

def length (u : ℤ) : ℕ := cellWindowLength P.r P.M 0 P.H u

theorem length_lower (h : P.Valid) (hr : 2 * P.r ≤ P.H) (u : ℤ) :
    (P.H : ℝ) / (2 * P.r) ≤ P.length u := by
  have hr' : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  have hrH : 2 * (P.r : ℝ) ≤ P.H := by exact_mod_cast hr
  apply le_trans _ (cellWindowLength_bounds hr' P.M 0 P.H u).1
  field_simp
  linarith

theorem length_pos (h : P.Valid) (hr : 2 * P.r ≤ P.H) (u : ℤ) : 0 < P.length u := by
  have hr' := h.hr
  have hH := h.hH
  exact Nat.cast_pos.mp ((by positivity : (0 : ℝ) < P.H / (2 * (P.r : ℝ))).trans_le
    (P.length_lower h hr u))

theorem index_bounds (h : P.Valid) {L : ℕ} {u : ℤ} (hu : u ∈ P.cells L) {j : ℤ}
    (hj : j ∈ integerCellWindow P.r P.M 0 P.H u) :
    0 < j ∧ j ≤ (L : ℤ) := by
  have hr : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  obtain ⟨hl, hh⟩ := P.cell_bounds h hu
  obtain ⟨ha, hb⟩ := (mem_integerCellWindow_iff hr P.M 0 P.H u j).mp hj
  rw [Int.cast_zero, add_zero] at ha hb
  unfold b at hl hh
  have hH : (0 : ℝ) < P.H := Nat.cast_pos.mpr h.hH
  have hpos : (0 : ℝ) < j := by nlinarith only [h.hM, h.hMG, hb, hh, hH, hr]
  have hle : (j : ℝ) ≤ L := by nlinarith only [hl, ha, h.hMG, h.hM, hr]
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hle⟩

theorem sum_length_le (h : P.Valid) (L : ℕ) :
    ∑ u ∈ P.cells L, P.length u ≤ L := by
  have hdisj : (P.cells L : Set ℤ).PairwiseDisjoint
      (integerCellWindow P.r P.M 0 P.H) := fun _ _ _ _ hne =>
    integerCellWindow_disjoint (Nat.cast_pos.mpr h.hr) 0 h.hH hne
  have hsub : (P.cells L).biUnion (integerCellWindow P.r P.M 0 P.H) ⊆
      Ioc (0 : ℤ) L := by
    intro j hj
    obtain ⟨u, hu, hj⟩ := mem_biUnion.mp hj
    exact mem_Ioc.mpr (P.index_bounds h hu hj)
  have hh := card_le_card hsub
  rw [card_biUnion hdisj] at hh
  simpa only [integerCellWindow, Int.card_Ioc, length, cellWindowLength,
    sub_zero, Int.toNat_natCast] using hh

theorem lower_nonneg (h : P.Valid) {L : ℕ} {u : ℤ} (hu : u ∈ P.cells L) :
    0 ≤ cellWindowLowerIndex P.r P.M 0 P.H u := by
  have hH : (0 : ℝ) < P.H := Nat.cast_pos.mpr h.hH
  have hh := (P.cell_bounds h hu).2
  unfold b at hh
  apply Int.floor_nonneg.mpr
  rw [Int.cast_zero]
  exact div_nonneg (by linarith [h.hM, h.hMG]) (Nat.cast_nonneg _)

theorem base_card (h : P.Valid) {L J : ℕ} (hJ : L ≤ J) (D s d : ℕ)
    {u : ℤ} (hu : u ∈ P.cells L) :
    (P.base J D s d u).card = actualRoughCount D d (P.start u) (P.length u) s := by
  have hr : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  have hlo := P.lower_nonneg h hu
  have he (j : ↥(Ioc 0 J)) : j ∈ P.window J u ↔
      ((j : ℕ) : ℤ) ∈ integerCellWindow P.r P.M 0 P.H u := by
    rw [mem_integerCellWindow_iff hr]
    rw [window, mem_filter, and_iff_right (mem_univ _), b]
  have hbounds (i : ℕ) (hi : i < P.length u) :
      ((P.start u + i : ℕ) : ℤ) ∈ integerCellWindow P.r P.M 0 P.H u := by
    unfold length cellWindowLength at hi
    unfold integerCellWindow start cellWindowStart
    rw [mem_Ioc]
    omega
  unfold actualRoughCount
  apply card_bij (fun (j : ↥(Ioc 0 J)) _ => (j : ℕ) - P.start u)
  · intro j hj
    obtain ⟨hw, hR⟩ := mem_filter.mp hj
    have hb := mem_Ioc.mp ((he j).mp hw)
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · unfold length cellWindowLength start cellWindowStart
      omega
    · rw [Nat.add_sub_of_le (by unfold start cellWindowStart; omega : P.start u ≤ (j : ℕ))]
      exact hR
  · intro i hi j hj hij
    have hi' := mem_Ioc.mp ((he i).mp (mem_filter.mp hi).1)
    have hj' := mem_Ioc.mp ((he j).mp (mem_filter.mp hj).1)
    apply Subtype.ext
    unfold start cellWindowStart at hij
    omega
  · intro i hi
    obtain ⟨hi, hR⟩ := mem_filter.mp hi
    have hb := hbounds i (mem_range.mp hi)
    have hx := P.index_bounds h hu hb
    let j : ↥(Ioc 0 J) := ⟨P.start u + i, mem_Ioc.mpr (by omega)⟩
    exact ⟨j, mem_filter.mpr ⟨(he j).mpr hb, hR⟩, Nat.add_sub_cancel_left _ _⟩

end LambertDigits.Resonance.Lattice.Grid
