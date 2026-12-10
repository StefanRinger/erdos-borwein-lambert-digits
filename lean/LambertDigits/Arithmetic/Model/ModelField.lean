import LambertDigits.Arithmetic.Model.ModelConnection

/-! # The concrete projected model field as a data object

This module uses no core contract. It keeps the actual chosen coupling
visible so that later transfer assumptions cannot contain freely
substituted laws.
-/

noncomputable section

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

def kernelField (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  field Y η gut (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (fun s => budget_data_raw_ac Y η gut s (K s))

end LambertDigits.Arithmetic.Model.PaperArray
