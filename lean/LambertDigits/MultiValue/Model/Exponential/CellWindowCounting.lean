import LambertDigits.MultiValue.Model.Exponential.ConcreteCells
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowCounting

/-! # Exact consecutive windows for the complete logarithmic mean

the leftmost admissible cell is defined with
`2 M`, where M is the full logarithmic mean, including outside centers.
Consequently nonnegativity of M suffices for all indices to lie in the
original truncated read range.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- The actual `2 M` lower edge gives the full read-range bounds
without separate restrictions on the pivot center. -/
theorem actual_cell_index_bounds (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hk : k ∈ C.actualCellNumbers Y P) {j : ℤ}
    (hj : InPaperCell P.angle (P.effectiveMean (C.mean Y))
      (gridCellLower P.H k) P.H (P.center P.pivot) j) :
    1 ≤ j ∧ j ≤ (C.L Y : ℤ) := by
  have hb := (mem_paperCellNumbers_iff hH k).mp hk
  change -P.angle * (C.L Y : ℝ) + 2 * P.totalMean (C.mean Y) ≤ gridCellLower P.H k ∧
    gridCellLower P.H k + (P.H : ℝ) ≤ -4 * P.H at hb
  change gridCellLower P.H k ≤ P.totalMean (C.mean Y) - (j : ℝ) * P.angle ∧
    P.totalMean (C.mean Y) - (j : ℝ) * P.angle < gridCellLower P.H k + P.H at hj
  have hHreal : (0 : ℝ) < P.H := Nat.cast_pos.mpr hH
  have hjpos : (0 : ℝ) < j := by nlinarith [hb.2, hj.2]
  have hjupper : (j : ℝ) ≤ C.L Y := by nlinarith [hb.1, hj.1]
  have hjpos' : (0 : ℤ) < j := by exact_mod_cast hjpos
  exact ⟨by omega, by exact_mod_cast hjupper⟩

def actualWindowIntegerEquiv (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y P) :
    ↥(C.actualCellWindow Y P k) ≃
      ↥(integerCellWindow P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k) where
  toFun j := ⟨(j.val.val : ℤ), (mem_integerCellWindow_iff hangle _ _ _ _ _).mpr
    ((C.mem_actualCellWindow Y P k j.val).mp j.property)⟩
  invFun j := by
    have hcell := (mem_integerCellWindow_iff hangle _ _ _ _ _).mp j.property
    have hb := C.actual_cell_index_bounds Y P k hangle htotal hH hk hcell
    have ht : (j.val.toNat : ℤ)=j.val := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨j.val.toNat, mem_Ioc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    apply (C.mem_actualCellWindow Y P k _).mpr
    rw [ht]
    exact hcell
  left_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv j := by
    apply Subtype.ext
    have hcell := (mem_integerCellWindow_iff hangle _ _ _ _ _).mp j.property
    have hb := C.actual_cell_index_bounds Y P k hangle htotal hH hk hcell
    exact Int.toNat_of_nonneg (by omega)

def actualWindowEquivFin (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y P) :
    ↥(C.actualCellWindow Y P k) ≃
      Fin (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k) :=
  (C.actualWindowIntegerEquiv Y P k hangle htotal hH hLJ hk).trans
    (integerCellWindowEquivFin P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k)

/-- exact integer windows for the complete logarithmic mean.
-/
theorem actualWindowEquivFin_spec (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y P) (j : ↥(C.actualCellWindow Y P k)) :
    j.val.val = (cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k).toNat+
      (C.actualWindowEquivFin Y P k hangle htotal hH hLJ hk j).val := by
  let E := C.actualWindowEquivFin Y P k hangle htotal hH hLJ hk
  have hK : 0 < cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k := by
    have hi := (E j).isLt
    omega
  have hstart := C.actual_cell_index_bounds Y P k hangle htotal hH hk
    ((mem_integerCellWindow_iff hangle _ _ _ _ _).mp (cellWindowStart_mem hK))
  have hh := cellWindowIndex_spec P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k
    ((C.actualWindowIntegerEquiv Y P k hangle htotal hH hLJ hk) j)
  change (j.val.val : ℤ) = cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k+
    ((E j).val : ℤ) at hh
  change j.val.val = _+(E j).val
  omega

/-- exact integer windows for the complete logarithmic mean.
-/
theorem actualCellWindow_card (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y P) :
    (C.actualCellWindow Y P k).card =
      cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr
    (C.actualWindowEquivFin Y P k hangle htotal hH hLJ hk)

/-- exact integer windows for the complete logarithmic mean.
-/
theorem actualCellBase_card_eq_range_sum (Y s : ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y P) (r : C.Dilation Y) :
    ((C.actualCellBase Y s P r k).card : ℝ) =
      ∑ i ∈ range (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k),
        if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+
          (cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k).toNat+i)
        then (1 : ℝ) else 0 := by
  let E := C.actualWindowEquivFin Y P k hangle htotal hH hLJ hk
  have he : ((C.actualCellBase Y s P r k).card : ℝ) =
      ∑ j : ↥(C.actualCellWindow Y P k),
        if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val.val) then (1 : ℝ) else 0 := by
    rw [show (∑ j : ↥(C.actualCellWindow Y P k),
      if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val.val) then (1 : ℝ) else 0) =
        ∑ j ∈ C.actualCellWindow Y P k,
          if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val) then (1 : ℝ) else 0 from
      sum_coe_sort (C.actualCellWindow Y P k)
        (fun j => if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val) then (1 : ℝ) else 0)]
    simp only [actualCellBase, sum_boole]
  rw [he, ← Equiv.sum_comp E.symm]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hj := C.actualWindowEquivFin_spec Y P k hangle htotal hH hLJ hk (E.symm i)
  change (E.symm i).val.val = _+(E (E.symm i)).val at hj
  rw [E.apply_symm_apply] at hj
  simp only [hj, Nat.add_assoc]

#print axioms actual_cell_index_bounds
#print axioms actualCellWindow_card
#print axioms actualCellBase_card_eq_range_sum

end LambertDigits.MultiValue.Model.Exponential.ModelData
