import LambertDigits.MultiValue.Model.Exponential.ConcretePivots
import LambertDigits.MultiValue.Model.Exponential.RealSelectedAtoms
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteSelection

/-! # The real-size selection of the actual full source

Every field of the finite tower is computed
from the true arithmetic member cells and the full reference count
vector. Completed and empty reserves are handled by the established
real-size prefix protocol.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def actualCardSelection (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) :
    RealCellSelection (C.ActualCellSites Y s w P) where
  base := fun c => (P.H : ℤ) * (c.2 : ℤ)
  size := fun c u => cardSize P.theta P.center (C.actualFullCard Y s w P x c u)
  label := fun _ u => (u.val : ℕ)
  members := C.actualTypicalMembers Y s w P x
  H := P.H
  k := P.gap
  L0 := P.L0
  blocks := P.blocks
  k_pos := P.gap_pos
  L0_nonneg := Nat.cast_nonneg _
  blocks_fit := P.blocks_fit
  threshold := fun _ => P.threshold

theorem actualCardSelection_length (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) :
    (C.actualCardSelection Y s w P x).ordered.length =
      ∑ r : C.Dilation Y, C.actualRowPivotCount Y s w P x r := by
  rw [RealCellSelection.ordered_length_pivots]
  calc
    _ = ∑ c : C.ActualCell Y P, C.actualCellPivotCount Y s w P x c := by
      apply sum_congr rfl
      intro c hc
      simp only [actualCardSelection, actualCellPivotCount, Int.cast_mul, Int.cast_natCast]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

theorem actualCardSelection_grid (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (c : C.ActualCell Y P) :
    ((C.actualCardSelection Y s w P x).H : ℤ) ∣
      (C.actualCardSelection Y s w P x).base c := dvd_mul_right _ _

theorem actualCardSelection_base_injective (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (hH : 0 < P.H)
    (c c' : C.ActualCell Y P) (hrow : c.1 = c'.1)
    (hbase : (C.actualCardSelection Y s w P x).base c =
      (C.actualCardSelection Y s w P x).base c') : c = c' := by
  apply Prod.ext hrow
  apply Subtype.ext
  have hHz : (P.H : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
  exact mul_left_cancel₀ hHz hbase

theorem actualCardSelection_reserve_card_le (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (hH : 0 < P.H)
    (i : Fin (C.actualCardSelection Y s w P x).ordered.length) :
    ((C.actualCardSelection Y s w P x).rowReserve Prod.fst i).card ≤ C.J Y := by
  let G := C.actualCellReadGeometry Y s w P hH
  exact (card_le_card inter_subset_left).trans
    (G.rowCards_card_le ((C.actualCardSelection Y s w P x).ordered.get i).1.1)

/-- The selected real size lies in precisely the printed complete-mean
band, even if its integer pivot height has a different order. -/
theorem actualCardSelection_size_bounds (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (hH : 0 < P.H)
    (i : Fin (C.actualCardSelection Y s w P x).ordered.length) :
    -P.angle * (C.L Y : ℝ) + 2 * P.totalMean (C.mean Y) ≤
        (C.actualCardSelection Y s w P x).sizeOf
          ((C.actualCardSelection Y s w P x).ordered.get i) ∧
      (C.actualCardSelection Y s w P x).sizeOf
          ((C.actualCardSelection Y s w P x).ordered.get i) ≤ -4 * (P.H : ℝ) := by
  let S := C.actualCardSelection Y s w P x
  let v := S.ordered.get i
  have hsel := (S.mem_ordered v).mp (S.ordered.get_mem i)
  have hb := S.selected_size_bounds hsel
  have hcell := (mem_paperCellNumbers_iff hH (v.1.2 : ℤ)).mp v.1.2.property
  have hbase : (S.base v.1 : ℝ) = gridCellLower P.H v.1.2 := by
    simp only [S, actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast]
  rw [hbase] at hb
  change gridCellLower P.H ↑v.1.2 ≤ S.sizeOf v ∧
    S.sizeOf v + P.gap < gridCellLower P.H ↑v.1.2 + (P.H : ℝ) at hb
  change -P.angle * (C.L Y : ℝ) + 2 * P.totalMean (C.mean Y) ≤ S.sizeOf v ∧
    S.sizeOf v ≤ -4 * (P.H : ℝ)
  exact ⟨hcell.1.trans hb.1, by linarith [hcell.2, P.gap_pos]⟩

/-- The exponent count in the atom is exactly the information score of
the same actual finite pivot record. -/
theorem actualPivotScore_pow (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (hθ : 0 < C.theta Y) :
    C.theta Y ^ (C.actualCardSelection Y s w P x).ordered.length =
      Real.exp (-C.score Y (C.actualPivotCounts Y s w P x)) := by
  have hs : (∑ r : C.Dilation Y,
      ((C.actualPivotCounts Y s w P x r : ℕ) : ℝ)) =
        ((C.actualCardSelection Y s w P x).ordered.length : ℝ) := by
    simp only [actualPivotCounts]
    rw [← Nat.cast_sum, ← C.actualCardSelection_length Y s w P x]
  rw [score, hs, one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hθ]

#print axioms actualCardSelection_length
#print axioms actualCardSelection_size_bounds
#print axioms actualPivotScore_pow

end LambertDigits.MultiValue.Model.Exponential.ModelData
