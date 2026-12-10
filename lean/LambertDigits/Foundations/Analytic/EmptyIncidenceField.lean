import LambertDigits.Arithmetic.Model.KernelData
import LambertDigits.Arithmetic.Model.Parameter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! shared empty incidence field.
Shared totalization for the actual the corresponding statement, the corresponding statement and the corresponding statement field families.
Provenance: constructor copied from
LambertDigits.NumberFields.Galois/ResonanceWindowFamily.lean, nullField; only its English name and
the import hull change. The original initial weights are retained.
The source coupling threshold is unchanged.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter

/-- An empty finite field used only to totalize scales below the existing
source-coupling threshold; the original initial weights are unchanged. -/
def emptyIncidenceField (J k : ℕ) (Y : ℝ) : ReadField (Fin (Q Y)) J k where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by intro s i z hz; simp only [mem_singleton] at hz; simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

#print axioms emptyIncidenceField
end LambertDigits.Foundations.Analytic
