import LambertDigits.Rates.Pisot.ParryGibbs

/-! # Partition size and transitions from a given lower bound on the cell lengths -/

noncomputable section
open Finset MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Rates.Pisot

namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ} (hβ : IsPisot β)

theorem cell_upper (i : (pisotPartition hβ).Cell) : cellLength hβ i ≤ 1 :=
  (sub_le_self _ ((pisotPartition hβ).left_nonneg i)).trans ((pisotPartition hβ).right_le_one i)

private theorem total_length : ∑ i, cellLength hβ i = 1 := by
  let P := pisotPartition hβ
  calc
    _ = ∑ i, volume.real (P.cell i) := by
      apply sum_congr rfl
      intro i _
      exact (Real.volume_real_Ico_of_le (P.left_lt_right i).le).symm
    _ = volume.real (⋃ i, P.cell i) := by
      rw [measureReal_iUnion_fintype P.pairwise_disjoint P.measurable_cell
        (fun i => by rw [IntervalPartition.cell, Real.volume_Ico]; finiteness)]
    _ = 1 := by rw [P.iUnion_cell, Real.volume_real_Ico_of_le zero_le_one, sub_zero]

theorem card_cells_of_lower {l : ℕ} (hl : 0 < l)
    (hlen : ∀ i, 1 / (l : ℝ) ≤ cellLength hβ i) :
    Fintype.card (pisotPartition hβ).Cell ≤ l := by
  have h := (sum_le_sum (s := univ) fun i _ => hlen i).trans (total_length hβ).le
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (Nat.cast_pos.mpr hl), one_mul] at h
  exact_mod_cast h

theorem transition_of_lower {r l : ℝ} (hr : β ≤ r)
    (hlen : ∀ i, 1 / l ≤ cellLength hβ i)
    (i j : (pisotPartition hβ).Cell) (h : 0 < transitionMatrix hβ i j) :
    1 / (r * l) ≤ transitionMatrix hβ i j := by
  rcases transitionMatrix_zero_or_length hβ i j with hz | he
  · exact False.elim (h.ne' hz)
  rw [he]
  have hb := zero_lt_one.trans hβ.1
  calc
    _ = 1 / l / r := by ring
    _ ≤ cellLength hβ j / r := div_le_div_of_nonneg_right (hlen j) (hb.le.trans hr)
    _ ≤ _ := div_le_div_of_nonneg_left (cellLength_pos hβ j).le (mul_pos hb (cellLength_pos hβ i))
      ((mul_le_of_le_one_right hb.le (cell_upper hβ i)).trans hr)

end LambertDigits.Pisot.Rates.Effective
