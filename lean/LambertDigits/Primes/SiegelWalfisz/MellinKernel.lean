module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The two absolute Mellin majorants

The integrals of x^-2 and log(x)x^-2 over (1,infinity) are both 1.
The second antiderivative is -(log x + 1)/x.
-/

public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

theorem hasDerivAt_neg_log_add_one_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -(Real.log y + 1) / y)
      (Real.log x / x ^ (2 : ℕ)) x := by
  refine ((((Real.hasDerivAt_log hx.ne').add_const 1).fun_neg).fun_div
    (hasDerivAt_id x) hx.ne').congr_deriv ?_
  simp only [id_eq]
  field_simp [hx.ne']
  <;> ring

theorem tendsto_neg_log_add_one_div :
    Tendsto (fun x : ℝ => -(Real.log x + 1) / x) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert (hl.add hi).neg using 1
  · ext x
    ring
  · norm_num

theorem integrableOn_Ioi_log_div_sq :
    IntegrableOn (fun x : ℝ => Real.log x / x ^ (2 : ℕ)) (Ioi (1 : ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := fun x : ℝ => -(Real.log x + 1) / x)
    (l := 0)
  · intro x hx
    exact hasDerivAt_neg_log_add_one_div (lt_of_lt_of_le zero_lt_one hx)
  · intro x hx
    exact div_nonneg (Real.log_nonneg hx.le) (sq_nonneg x)
  · exact tendsto_neg_log_add_one_div

theorem integral_Ioi_log_div_sq :
    (∫ x : ℝ in Ioi (1 : ℝ), Real.log x / x ^ (2 : ℕ)) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun x : ℝ => -(Real.log x + 1) / x)
    (f' := fun x : ℝ => Real.log x / x ^ (2 : ℕ))
    (fun x hx => hasDerivAt_neg_log_add_one_div
      (lt_of_lt_of_le zero_lt_one hx))
    integrableOn_Ioi_log_div_sq tendsto_neg_log_add_one_div
  simpa using h

theorem integrableOn_Ioi_inv_sq :
    IntegrableOn (fun x : ℝ => 1 / x ^ (2 : ℕ)) (Ioi (1 : ℝ)) := by
  simpa [Real.rpow_neg_ofNat, one_div] using
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)

theorem integral_Ioi_inv_sq :
    (∫ x : ℝ in Ioi (1 : ℝ), 1 / x ^ (2 : ℕ)) = 1 := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  norm_num [Real.rpow_neg_ofNat, one_div] at h
  simpa only [one_div] using h

theorem mellinKernel_le_inv_sq {x σ : ℝ} (hx : 1 ≤ x) (hσ : 1 ≤ σ) :
    x ^ (-σ - 1) ≤ 1 / x ^ (2 : ℕ) := by
  calc
    _ ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by simp [Real.rpow_neg_ofNat, one_div]

theorem log_mellinKernel_le_log_div_sq {x σ : ℝ} (hx : 1 ≤ x) (hσ : 1 ≤ σ) :
    Real.log x * x ^ (-σ - 1) ≤ Real.log x / x ^ (2 : ℕ) := by
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (mellinKernel_le_inv_sq hx hσ) (Real.log_nonneg hx)

#print axioms integral_Ioi_log_div_sq
#print axioms integral_Ioi_inv_sq

end LambertDigits.Primes.SiegelWalfisz
