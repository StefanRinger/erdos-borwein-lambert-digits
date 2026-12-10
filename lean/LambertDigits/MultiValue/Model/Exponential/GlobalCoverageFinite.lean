import LambertDigits.MultiValue.Model.Exponential.OverallMean
import LambertDigits.MultiValue.Model.Exponential.CellBaseMoments

/-! # Exact global summation of the same selected full cards

actual full-cell read windows are disjoint
subsets of the same word interval. The local mask cost is summed once,
and the original coupled cell expectations are retained exactly.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
  LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- the total length of the actual disjoint
full-cell windows is bounded by the true word length.
-/
theorem sum_actual_cellWindowLength_le (Y : ℕ) (P : CellParameters rank)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y)) (hH : 0 < P.H) :
    (∑ c : ↥(C.actualCellNumbers Y P),
      cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c) ≤ C.L Y := by
  let windows := integerCellWindow P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H
  have hdisj : (C.actualCellNumbers Y P : Set ℤ).PairwiseDisjoint windows := by
    intro k _ k' _ hne
    exact integerCellWindow_disjoint hangle (P.center P.pivot) hH hne
  have hsub : (C.actualCellNumbers Y P).biUnion windows ⊆ Ioc (0 : ℤ) (C.L Y : ℤ) := by
    intro j hj
    obtain ⟨k, hk, hj⟩ := mem_biUnion.mp hj
    obtain ⟨hlo, hhi⟩ := C.actual_cell_index_bounds Y P k hangle htotal hH hk
      ((mem_integerCellWindow_iff hangle _ _ _ _ _).mp hj)
    exact mem_Ioc.mpr ⟨by omega, hhi⟩
  have hh := card_le_card hsub
  rw [card_biUnion hdisj] at hh
  rw [sum_coe_sort]
  simpa only [windows, integerCellWindow, Int.card_Ioc, cellWindowLength,
    sub_zero, Int.toNat_natCast] using hh

/-- summing the true local cell estimates
loses at most the word length times the per-site mask cost.
-/
theorem actualMeanPivotCount_lower_from_cells (Y : ℕ) (P : SelectionParameters rank)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.toCellParameters.totalMean (C.mean Y))
    (hH : 0 < P.H) (base cost : ℝ) (hcost : 0 ≤ cost)
    (hcell : ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y P),
      base - cost * (cellWindowLength P.angle (P.toCellParameters.effectiveMean (C.mean Y))
        (P.center P.pivot) P.H c : ℝ) ≤ C.actualCellMean Y P (r, c)) :
    (Fintype.card (C.Dilation Y) : ℝ) *
        ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * base - cost * C.L Y) ≤
      C.actualMeanPivotCount Y P := by
  let K : ↥(C.actualCellNumbers Y P) → ℕ := fun c =>
    cellWindowLength P.angle (P.toCellParameters.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c
  have hsumK : (∑ c : ↥(C.actualCellNumbers Y P), (K c : ℝ)) ≤ C.L Y := by
    exact_mod_cast C.sum_actual_cellWindowLength_le Y P hangle htotal hH
  have hrow (r : C.Dilation Y) :
      (Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * base - cost * C.L Y ≤
        ∑ c : ↥(C.actualCellNumbers Y P), C.actualCellMean Y P (r, c) := by
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset ↥(C.actualCellNumbers Y P))) => hcell r c)
    have he : (∑ c : ↥(C.actualCellNumbers Y P), (base - cost * (K c : ℝ))) =
        (Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * base -
          cost * ∑ c : ↥(C.actualCellNumbers Y P), (K c : ℝ) := by
      rw [sum_sub_distrib, sum_const, ← mul_sum]
      simp only [card_univ, nsmul_eq_mul]
    change (∑ c : ↥(C.actualCellNumbers Y P), (base - cost * (K c : ℝ))) ≤ _ at hs
    rw [he] at hs
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsumK hcost) _).trans hs
  rw [C.actualMeanPivotCount_eq_sum_cells Y P hQ hN]
  calc
    _ = ∑ _r : C.Dilation Y,
        ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * base - cost * C.L Y) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun r _ => hrow r)

#print axioms sum_actual_cellWindowLength_le
#print axioms actualMeanPivotCount_lower_from_cells

end LambertDigits.MultiValue.Model.Exponential.ModelData
