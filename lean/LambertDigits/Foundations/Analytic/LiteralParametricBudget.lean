import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PBudget
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.FinalCorrelationBound

noncomputable section
open Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:parametric, the literal canonical column count meets the numerical centering budget.
-/
theorem literalParametricCountBudget (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W) :
    100 * (primeSupplyCount W L : ℝ) ≤ Real.log L := by
  have hm := primeSupplyCount_mul_bound W L (by linarith) hL
  have hj : (0 : ℝ) ≤ primeSupplyCount W L := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hW hj
  nlinarith

/-- Paper: as:parametric, the printed centering term on the exact eta=exp(-J) scale.
-/
theorem literalParametricCenteringScale (L W : ℝ) (h ℓ : ℕ)
    (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (hℓ : (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    (ℓ : ℝ) * (1 + (h : ℝ)) * (2 : ℝ) ^ primeSupplyCount W L *
      (Real.exp (-(primeSupplyCount W L : ℝ)))⁻¹ * L ^ (-1 / 20 : ℝ) ≤
        3 * Real.exp (-(primeSupplyCount W L : ℝ)) := by
  have hi : (Real.exp (-(primeSupplyCount W L : ℝ)))⁻¹ =
      Real.exp (primeSupplyCount W L : ℝ) := by rw [Real.exp_neg, inv_inv]
  rw [hi]
  apply le_trans _ (p_centering_budget L (primeSupplyCount W L) h ℓ hL
    (literalParametricCountBudget L W hL hW) hh hℓ)
  have hr : 1 + (h : ℝ) ≤ 2 * h + 1 := by
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg ℓ)) (by positivity))
      (Real.exp_pos _).le) (Real.rpow_nonneg (zero_le_one.trans hL) _)

/-- Paper: eq:as-parametric (equation (the corresponding statement)), the final graph term on the same literal eta and K scales.
-/
theorem literalParametricSpectralScale (C W : ℝ) (J : ℕ)
    (hC : 0 ≤ C) (hW : 0 < W)
    (hchoice : Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1)) :
    Real.exp (4 * (J : ℝ)) * (Real.exp (-(J : ℝ)))⁻¹ *
      (C / Real.sqrt W) ^ J ≤ Real.exp (-(J : ℝ)) := by
  have hi : (Real.exp (-(J : ℝ)))⁻¹ = Real.exp (J : ℝ) := by
    rw [Real.exp_neg, inv_inv]
  have he : Real.exp (4 * (J : ℝ)) * Real.exp (J : ℝ) = Real.exp (5 * (J : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hi, he]
  exact quantitative_spectral_term C W J hC hW hchoice

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalParametricCountBudget
#print axioms LambertDigits.Foundations.Analytic.literalParametricCenteringScale
#print axioms LambertDigits.Foundations.Analytic.literalParametricSpectralScale
