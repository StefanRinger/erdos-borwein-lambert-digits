import LambertDigits.NumberFields.Galois.ResonanceKernelNormalization
import LambertDigits.NumberFields.Binary.Law.ResonanceField
import LambertDigits.NumberFields.Binary.Law.SourceRates
import LambertDigits.NumberFields.Binary.Law.DataSourceTail

/-! # The collision budget with a fixed finite class-weight bound -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.KernelNormalization
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
/-- The actual budget inequality requires no identification of cell types. -/
theorem budget_denominator {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) {C : ℕ} {Y η A N W : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hη : 0 < η) (hN : 0 < N)
    (hk : (LambertDigits.Additive.Model.TameModel.k C Y : ℝ) / N ≤ 6 / η)
    (hdichte : divisorDensity (D Y) ≤ A * rhoMajorant Y)
    (hbudget : F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y *
      divisorDensity (D Y) * W * Real.log (w Y + 1)) :
    F.Kbar / N ≤ normBudget (W * A) η Y := by
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdichte
      (by positivity : 0 ≤ 2 * (LambertDigits.Additive.Model.TameModel.k C Y : ℝ))) hW) (log_w_nonneg Y)
  have hnorm := div_le_div_of_nonneg_right (hbudget.trans hstep) hN.le
  have hcoef : 0 ≤ 2 * A * rhoMajorant Y * W * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) hW) (log_w_nonneg Y)
  calc
    _ ≤ (2 * (LambertDigits.Additive.Model.TameModel.k C Y : ℝ) * (A * rhoMajorant Y) * W *
        Real.log (w Y + 1)) / N := hnorm
    _ = ((LambertDigits.Additive.Model.TameModel.k C Y : ℝ) / N) *
        (2 * A * rhoMajorant Y * W * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * A * rhoMajorant Y * W * Real.log (w Y + 1)) :=
      mul_le_mul_of_nonneg_right hk hcoef
    _ = normBudget (W * A) η Y := by unfold normBudget; ring

#print axioms budget_denominator
end LambertDigits.NumberFields.Binary.Law.KernelNormalization
