import LambertDigits.Arithmetic.Model.MinusModelEmptyTheorem
import LambertDigits.Arithmetic.Model.MinusRecovery
import LambertDigits.Arithmetic.Model.MinusLocalMean

/-!
# Arithmetic minus transfer at fixed η

The already restricted model field is first connected to the actual
sample; only then is the dilation average removed on one side.
Each of the three error budgets receives ε/3.
-/

noncomputable section

namespace LambertDigits.Arithmetic.Model

theorem local_mean_minus_empty_of_contracts (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) : localMeanMinusEmpty := by
  obtain ⟨YM, hYM, hModel⟩ := hModell
  intro η hη hη4 ε hε
  obtain ⟨YL, hYL, hLeerModell⟩ :=
    MinusArray.model_empty_threshold hLeer hBudget hProjektion hTeiler
      η hη hη4 (ε / 3) (by positivity)
  obtain ⟨YR, hYR, hRest⟩ :=
    MinusArray.recovery_threshold η hη hη4 (ε / 3) (by positivity)
  obtain ⟨YP, hPosition⟩ :=
    PaperArray.arith_cell_mean_threshold (ε / 3) (by positivity)
  refine ⟨max YM (max YL (max YR YP)), hYM.trans (le_max_left _ _), ?_⟩
  intro Y hY
  have hMY : YM ≤ Y := (le_max_left _ _).trans hY
  have hLY : YL ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hrest : max YR YP ≤ Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  have hRY : YR ≤ Y := (le_max_left _ _).trans hrest
  have hPY : YP ≤ Y := (le_max_right _ _).trans hrest
  let K : ∀ s : Fin (PaperParameter.Q Y), PaperParameter.ModelCoupling Y s :=
    fun s => Classical.choice (hModel Y hMY s)
  have hlo := hLeerModell Y hLY (PaperArray.goodClass Y) K
  have hr := hRest Y hRY K
  have hp := hPosition Y hPY η hη (by linarith) emptyMinusIndicator
    (fun m => by unfold emptyMinusIndicator; split_ifs <;> norm_num)
    (fun m => by unfold emptyMinusIndicator; split_ifs <;> norm_num)
  have hpu := (abs_le.mp hp).2
  linarith

theorem empty_minus_dyadic_of_contracts (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) : emptyMinusDyadic :=
  empty_minus_dyadic_of_local_mean
    (local_mean_minus_empty_of_contracts hLeer hBudget hProjektion hModell hTeiler)

#print axioms local_mean_minus_empty_of_contracts
#print axioms empty_minus_dyadic_of_contracts

end LambertDigits.Arithmetic.Model
