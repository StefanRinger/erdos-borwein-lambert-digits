import LambertDigits.Pisot.Effective.CellBounds
import LambertDigits.Pisot.Effective.CutSeparation
import LambertDigits.Pisot.Effective.Separation

/-! # Effective bounds for the concrete Parry partition and its transition kernel -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Rates.Pisot
namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ} (hβ : IsPisot β)
local notation "n" => minimalPolynomialCode β

theorem cell_lower (i : (pisotPartition hβ).Cell) :
    1 / (L n : ℝ) ≤ cellLength hβ i :=
  cut_separation hβ (fun _ => stable_gap hβ)
    ((pisotPartition hβ).right_mem i) ((pisotPartition hβ).left_mem i)
    ((pisotPartition hβ).left_lt_right i)

theorem card_cells : Fintype.card (pisotPartition hβ).Cell ≤ L n :=
  card_cells_of_lower hβ (L_pos n) (cell_lower hβ)

theorem transition_lower (i j : (pisotPartition hβ).Cell)
    (h : 0 < transitionMatrix hβ i j) :
    1 / ((R n : ℝ) * L n) ≤ transitionMatrix hβ i j :=
  transition_of_lower hβ (beta_le hβ) (cell_lower hβ) i j h

end LambertDigits.Pisot.Rates.Effective
