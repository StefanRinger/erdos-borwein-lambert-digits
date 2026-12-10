import LambertDigits.PrimeInputs.PrimeBlockAbel
import Mathlib.Tactic.FunProp

/-!
# The oscillating main integral in the middle principal-character case

Integration by parts directly gives factor 1/(|t| log a).
We keep the original y endpoints, so no additional substitution
in the Lebesgue integrals is required.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

def oscillatoryAntiderivative (t y : ℝ) : ℂ :=
  Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I) /
    ((t : ℂ) * Complex.I * (Real.log y : ℂ))

def oscillatoryRemainder (t y : ℝ) : ℂ :=
  Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I) /
    ((t : ℂ) * Complex.I * (y : ℂ) * (Real.log y : ℂ) ^ (2 : ℕ))

theorem has_deriv_at_oscillatory_antiderivative {t y : ℝ}
    (ht : t ≠ 0) (hy : 1 < y) :
    HasDerivAt (oscillatoryAntiderivative t)
      (primeAbelWeight t y - oscillatoryRemainder t y) y := by
  have hy0 : y ≠ 0 := (zero_lt_one.trans hy).ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hlc : (Real.log y : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hy).ne'
  have he := ((((Real.hasDerivAt_log hy0).const_mul t).ofReal_comp).mul_const
    Complex.I).cexp
  have hd := ((Real.hasDerivAt_log hy0).ofReal_comp).const_mul ((t : ℂ) * Complex.I)
  refine (he.div hd (mul_ne_zero (mul_ne_zero htc Complex.I_ne_zero) hlc)).congr_deriv ?_
  dsimp [primeAbelWeight, oscillatoryRemainder]
  push_cast
  field_simp [htc, hyc, hlc, Complex.I_ne_zero]

theorem norm_oscillatory_antiderivative {t y : ℝ} (hy : 1 < y) :
    ‖oscillatoryAntiderivative t y‖ = 1 / (|t| * Real.log y) := by
  simp only [oscillatoryAntiderivative, norm_div, Complex.norm_exp_ofReal_mul_I,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_pos (Real.log_pos hy)]

theorem norm_oscillatory_remainder {t y : ℝ} (hy : 1 < y) :
    ‖oscillatoryRemainder t y‖ = 1 / (|t| * y * (Real.log y) ^ (2 : ℕ)) := by
  simp only [oscillatoryRemainder, norm_div, Complex.norm_exp_ofReal_mul_I,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, abs_of_pos (Real.log_pos hy), abs_of_pos (zero_lt_one.trans hy)]

theorem continuous_at_oscillatory_remainder {t y : ℝ} (ht : t ≠ 0) (hy : 1 < y) :
    ContinuousAt (oscillatoryRemainder t) y := by
  have hy0 : y ≠ 0 := (zero_lt_one.trans hy).ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hlc : (Real.log y : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hy).ne'
  have hphase : ContinuousAt
      (fun x : ℝ => Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I)) y := by
    fun_prop (disch := assumption)
  exact hphase.div
    ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
      ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hy0)).pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero htc Complex.I_ne_zero) hyc)
      (pow_ne_zero 2 hlc))

theorem integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ y in a..b, 1 / (y * (Real.log y) ^ (2 : ℕ))) =
      (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.log x)⁻¹)
        (1 / (y * (Real.log y) ^ (2 : ℕ))) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy1 : 1 < y := ha.trans_le hy.1
    have hy0 : y ≠ 0 := (zero_lt_one.trans hy1).ne'
    have hl0 : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
    refine (((Real.hasDerivAt_log hy0).inv hl0).neg).congr_deriv ?_
    field_simp
  have hc : ContinuousOn (fun y : ℝ => 1 / (y * (Real.log y) ^ (2 : ℕ)))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have hy1 := ha.trans_le hy.1
    have hy0 : y ≠ 0 := (zero_lt_one.trans hy1).ne'
    have hl0 : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hy0).pow 2))
        (mul_ne_zero hy0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  simpa only [neg_sub_neg] using hi

/-- The uniform bound used in the paper after integration by parts,
with the concrete absolute factor 2. -/
theorem norm_integral_prime_abel_weight_le {t a b : ℝ}
    (ht : t ≠ 0) (ha : 1 < a) (hab : a ≤ b) :
    ‖∫ y in Set.Ioc a b, primeAbelWeight t y‖ ≤
      2 / (|t| * Real.log a) := by
  have hab1 : 1 < b := ha.trans_le hab
  have hkernel : IntervalIntegrable (primeAbelWeight t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro y hy
    exact (has_deriv_at_prime_abel_weight t (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  have hrest : IntervalIntegrable (oscillatoryRemainder t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro y hy
    exact (continuous_at_oscillatory_remainder ht (ha.trans_le hy.1)).continuousWithinAt
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (oscillatoryAntiderivative t)
        (primeAbelWeight t y - oscillatoryRemainder t y) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact has_deriv_at_oscillatory_antiderivative ht (ha.trans_le hy.1)
  have hformula := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hkernel.sub hrest)
  rw [intervalIntegral.integral_sub hkernel hrest] at hformula
  have hnormrest : (∫ y in a..b, ‖oscillatoryRemainder t y‖) =
      (1 / |t|) * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := by
    calc
      _ = ∫ y in a..b, (1 / |t|) * (1 / (y * (Real.log y) ^ (2 : ℕ))) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hab] at hy
        dsimp only
        rw [norm_oscillatory_remainder (ha.trans_le hy.1)]
        simp only [one_div, mul_inv_rev]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_sq ha hab]
  have hrestBound : ‖∫ y in a..b, oscillatoryRemainder t y‖ ≤
      (1 / |t|) * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := by
    rw [← hnormrest]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  rw [← intervalIntegral.integral_of_le hab, sub_eq_iff_eq_add.mp hformula]
  calc
    _ ≤ ‖oscillatoryAntiderivative t b - oscillatoryAntiderivative t a‖ +
        ‖∫ y in a..b, oscillatoryRemainder t y‖ := norm_add_le _ _
    _ ≤ (‖oscillatoryAntiderivative t b‖ + ‖oscillatoryAntiderivative t a‖) +
        (1 / |t|) * ((Real.log a)⁻¹ - (Real.log b)⁻¹) :=
      add_le_add (norm_sub_le _ _) hrestBound
    _ = _ := by
      rw [norm_oscillatory_antiderivative hab1, norm_oscillatory_antiderivative ha]
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring

#print axioms norm_integral_prime_abel_weight_le

end LambertDigits.PrimeInputs
