import LambertDigits.Arithmetic.Model.KernelRates
import LambertDigits.Arithmetic.Model.MinusModelField

/-! # The two budget majorants for minus lists

The arithmetic parameters and majorants are unchanged.
Only the finite reading field carries the negative landing relation.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.MinusArray
open PaperParameter PaperArray

theorem kernel_field_norm_budget (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (hm : x0 Y < ell Y) (hr : (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ C * rhoMajorant Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).Kbar / J Y η ≤ normBudget C η Y := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < J Y η := by exact_mod_cast J_pos Y hη hη1 hm
  have hk := candidates_div_j_le Y η hη hη1 hm hr
  have hb := kernel_field_budget_density hBudget hProjektion Y η hηhalf hdQ gut K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte (by positivity : 0 ≤ 2 * (k Y : ℝ))) (log_w_nonneg Y)
  have hh : (kernelField Y η gut K).Kbar ≤
      2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1) := hb.trans hstep
  have hnorm := div_le_div_of_nonneg_right hh hJ.le
  have hcoef : 0 ≤ 2 * C * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hlast := mul_le_mul_of_nonneg_right hk hcoef
  calc
    (kernelField Y η gut K).Kbar / J Y η ≤
        (2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1)) / J Y η := hnorm
    _ = ((k Y : ℝ) / J Y η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := hlast
    _ = normBudget C η Y := by unfold normBudget; ring

theorem kernel_field_norm_codegree_budget {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hK : (kernelField Y η gut K).Kbar / J Y η ≤ normBudget C η Y) :
    (codegree Y : ℝ) * (kernelField Y η gut K).Kbar / J Y η ≤ normCodegreeBudget C η Y := by
  have hkn : 0 ≤ (kernelField Y η gut K).Kbar / J Y η :=
    div_nonneg (kernelField Y η gut K).Kbar_nonneg (Nat.cast_nonneg _)
  have hh := mul_le_mul (codegree_le_paper Y) hK hkn (by unfold B1; positivity)
  simpa only [normCodegreeBudget, mul_div_assoc] using hh

#print axioms kernel_field_norm_budget

end LambertDigits.Arithmetic.Model.MinusArray
