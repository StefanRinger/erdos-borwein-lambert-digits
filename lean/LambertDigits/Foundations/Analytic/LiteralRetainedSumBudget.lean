import LambertDigits.Foundations.Analytic.LiteralParametricBudget
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingBinCount

noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:parametric, summing the literal retained
single-bin estimate and dividing by the original S times V loses no local factor.
-/
theorem literalRetainedBinBudget (S V C L W : ℝ) (J : ℕ)
    (hS : 1 ≤ S) (hV : W^J ≤ V) (hC : 0 ≤ C) (hL : 0 < L) (hW : 1 ≤ W)
    (hchoice : Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1))
    (herr : (L / Real.exp (-(J:ℝ))) * Real.exp (-L) ≤ Real.exp (-(J:ℝ)))
    (B : ℝ) (hB : 0 ≤ B) (hbins : B ≤ 101*L/Real.exp (-(J:ℝ))) :
    B*(2*S*Real.exp (4*J)*(C*Real.sqrt W)^J/L+3*Real.exp (-L))/(S*V) ≤
      505*Real.exp (-(J:ℝ)) := by
  let η := Real.exp (-(J:ℝ))
  have hη : 0 < η := Real.exp_pos _
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hWJ : 1 ≤ W^J := one_le_pow₀ hW
  have hVone : 1 ≤ V := hWJ.trans hV
  have hVp : 0 < V := zero_lt_one.trans_le hVone
  have hSV : 1 ≤ S*V := one_le_mul_of_one_le_of_one_le hS hVone
  have hsqrt : 0 < Real.sqrt W := Real.sqrt_pos.mpr hWp
  have hratio : (C*Real.sqrt W)^J / W^J = (C/Real.sqrt W)^J := by
    rw [← div_pow]
    congr 1
    apply (div_eq_div_iff hWp.ne' hsqrt.ne').mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hWp.le]
  have hspec := literalParametricSpectralScale C W J hC hWp hchoice
  have hmain : (101*L/η)*(2*S*Real.exp (4*J)*(C*Real.sqrt W)^J/L)/(S*V) ≤
      202*η := by
    calc
      _ = 202*(Real.exp (4*J)*η⁻¹*((C*Real.sqrt W)^J/V)) := by
        field_simp
        <;> ring
      _ ≤ 202*(Real.exp (4*J)*η⁻¹*((C*Real.sqrt W)^J/W^J)) := by
        gcongr
      _ = 202*(Real.exp (4*J)*η⁻¹*(C/Real.sqrt W)^J) := by rw [hratio]
      _ ≤ 202*η := mul_le_mul_of_nonneg_left hspec (by norm_num)
  have herr' : (101*L/η)*(3*Real.exp (-L))/(S*V) ≤ 303*η := by
    calc
      _ ≤ (101*L/η)*(3*Real.exp (-L))/1 := by gcongr
      _ = 303*((L/η)*Real.exp (-L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr (by norm_num)
  calc
    _ ≤ (101*L/η)*(2*S*Real.exp (4*J)*(C*Real.sqrt W)^J/L+
          3*Real.exp (-L))/(S*V) := by gcongr
    _ = (101*L/η)*(2*S*Real.exp (4*J)*(C*Real.sqrt W)^J/L)/(S*V)+
          (101*L/η)*(3*Real.exp (-L))/(S*V) := by ring
    _ ≤ 202*η+303*η := add_le_add hmain herr'
    _ = _ := by ring

/-- Paper: as:parametric, the final finite triangle
argument uses the lower bound for the same retained mass S_0.
-/
theorem literalCorrelationThreePieces (raw retained F : ℂ)
    (M S0 Ec Ed Er : ℝ) (hM : 0 < M) (hmass : M/2 ≤ S0)
    (hc : ‖raw-(S0:ℂ)*F‖ ≤ M*Ec)
    (hd : ‖raw-retained‖ ≤ M*Ed) (hr : ‖retained‖ ≤ M*Er) :
    ‖F‖ ≤ 2*(Ec+Ed+Er) := by
  have hS0 : 0 < S0 := (by positivity : 0 < M/2).trans_le hmass
  have ht : ‖(S0:ℂ)*F‖ ≤
      ‖raw-(S0:ℂ)*F‖+‖raw-retained‖+‖retained‖ := by
    calc
      _ = ‖(raw-(raw-(S0:ℂ)*F)-retained)+retained‖ := by congr 1; ring
      _ ≤ ‖raw-(raw-(S0:ℂ)*F)-retained‖+‖retained‖ := norm_add_le _ _
      _ = ‖(raw-retained)-(raw-(S0:ℂ)*F)‖+‖retained‖ := by congr 2; ring
      _ ≤ (‖raw-retained‖+‖raw-(S0:ℂ)*F‖)+‖retained‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS0.le] at ht
  have hmn := mul_le_mul_of_nonneg_right hmass (norm_nonneg F)
  have hmul : M*‖F‖ ≤ M*(2*(Ec+Ed+Er)) := by nlinarith
  exact (mul_le_mul_iff_right₀ hM).mp hmul

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalRetainedBinBudget
#print axioms LambertDigits.Foundations.Analytic.literalCorrelationThreePieces
