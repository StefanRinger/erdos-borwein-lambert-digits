import LambertDigits.Arithmetic.Model.ModelEmptyTheorem
import LambertDigits.Arithmetic.Model.TransferReduction
import LambertDigits.Arithmetic.Model.LocalMean
import LambertDigits.Arithmetic.Model.RecoveryBound

/-! # Theorem from separate core and arithmetic inputs
-/

noncomputable section

namespace LambertDigits.Arithmetic.Model

theorem local_mean_empty_of_contracts (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) : localMeanEmpty := by
  have hTransfer := void_transfer_of_recovery restoration_cost
  obtain ⟨YM, hYM, hModel⟩ := hModell
  intro η hη hη4 ε hε
  obtain ⟨YL, hYL, hLeerModell⟩ :=
    model_empty_threshold hLeer hBudget hProjektion hTeiler η hη hη4 (ε / 2) (by positivity)
  obtain ⟨YT, hYT, hTrue⟩ := hTransfer η hη hη4 (ε / 2) (by positivity)
  refine ⟨max YM (max YL YT), hYM.trans (le_max_left _ _), ?_⟩
  intro Y hY
  have hMY : YM ≤ Y := (le_max_left _ _).trans hY
  have hLY : YL ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hTY : YT ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  let K : ∀ s : Fin (PaperParameter.Q Y), PaperParameter.ModelCoupling Y s :=
    fun s => Classical.choice (hModel Y hMY s)
  have hlo := hLeerModell Y hLY (PaperArray.goodClass Y) K
  have hhi := hTrue Y hTY K
  linarith

theorem empty_dyadic_of_contracts (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) : emptyDyadic :=
  empty_dyadic_of_local_mean
    (local_mean_empty_of_contracts hLeer hBudget hProjektion hModell hTeiler)

#print axioms local_mean_empty_of_contracts
#print axioms empty_dyadic_of_contracts

end LambertDigits.Arithmetic.Model
