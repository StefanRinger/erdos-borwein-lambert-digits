import LambertDigits.Arithmetic.Model.Assumptions

/-! # The checked position comparison discharges part of the transfer -/

namespace LambertDigits.Arithmetic.Model

theorem void_transfer_of_recovery (h : restorationCost) :
    arithmeticVoidTransfer := by
  intro η hη hη4 ε hε
  obtain ⟨Y1, hY1, hrest⟩ := h η hη hη4 (ε / 2) (by positivity)
  obtain ⟨Y2, hpos⟩ := PaperArray.arith_cell_mean_threshold (ε / 2) (by positivity)
  refine ⟨max Y1 Y2, hY1.trans (le_max_left _ _), ?_⟩
  intro Y hY K
  have hr := hrest Y ((le_max_left _ _).trans hY) K
  have hp := hpos Y ((le_max_right _ _).trans hY) η hη (by linarith)
    emptyIndicator
    (fun m => by unfold emptyIndicator; split_ifs <;> norm_num)
    (fun m => by unfold emptyIndicator; split_ifs <;> norm_num)
  have hup := (abs_le.mp hp).2
  linarith

#print axioms void_transfer_of_recovery

end LambertDigits.Arithmetic.Model
