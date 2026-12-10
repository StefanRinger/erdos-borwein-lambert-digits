import LambertDigits.MultiValue.Model.Exponential.ConcreteCells
import LambertDigits.MultiValue.Model.Exponential.RealSelection

/-! # Exact full-block parameters and finite selected-card counts -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

/-- The gap and reserve threshold used by the literal real-size selection.
The number of full blocks is always the floor of H/(gap+L0). -/
structure SelectionParameters (rank : ℕ) extends CellParameters rank where
  gap : ℝ
  gap_pos : 0 < gap
  threshold : ℝ

instance {rank : ℕ} : Coe (SelectionParameters rank) (CellParameters rank) :=
  ⟨SelectionParameters.toCellParameters⟩

namespace SelectionParameters
variable {rank : ℕ} (P : SelectionParameters rank)

def blocks : ℕ := ⌊(P.H : ℝ) / (P.gap + P.L0)⌋₊

theorem blocks_fit : (P.blocks : ℝ) * (P.gap + P.L0) ≤ P.H := by
  have hpos : 0 < P.gap + P.L0 := add_pos_of_pos_of_nonneg P.gap_pos (Nat.cast_nonneg _)
  exact (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hpos.le))

end SelectionParameters

/-- Each occupied bottom contributes at most one actual member. -/
theorem realCellPivotCount_le_card {ι : Type*} [DecidableEq ι]
    (M : Finset ι) (size : ι → ℝ) (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ)
    (hk : 0 ≤ k) (hL : 0 ≤ L) :
    realCellPivotCount M size b H k L blocks threshold ≤ M.card := by
  rw [← realSelectedCards_card M size (fun _ => 0) b H k L blocks threshold hk hL]
  exact card_le_card (fun _ hu => realSelectedCards_mem M size (fun _ => 0) b H k L blocks threshold hu)

end LambertDigits.MultiValue.Model.Exponential
