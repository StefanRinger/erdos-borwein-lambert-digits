import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed Gaussian moments for the local Skellam estimate

The constants are genuine finite integrals of fixed Gaussian functions.
Their scaling is proved exactly, keeping the error uniform in μ.
-/

noncomputable section
open MeasureTheory

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the fixed even Gaussian
moment used as an absolute error constant. -/
def gaussianEvenMoment (c : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ (2 * k) * Real.exp (-c * x ^ 2)

/-- Paper: app:proof-single-gap (Appendix C.2), every Gaussian moment
used in the local estimate is integrable. -/
theorem gaussianEvenMomentIntegrable {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-c * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hc
    (s := ((2 * k : ℕ) : ℝ)) (by
      exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using h

/-- Paper: app:proof-single-gap (Appendix C.2), the moment constants
are nonnegative. -/
theorem gaussianEvenMomentNonnegative (c : ℝ) (k : ℕ) :
    0 ≤ gaussianEvenMoment c k := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le

/-- Paper: app:proof-single-gap (Appendix C.2), the exact change of
scale of the even Gaussian moments. -/
theorem gaussianEvenMomentScaling (c : ℝ) {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    gaussianEvenMoment (c * μ) k =
      gaussianEvenMoment c k / (μ ^ k * Real.sqrt μ) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hpow : Real.sqrt μ ^ (2 * k) = μ ^ k := by
    rw [pow_mul, Real.sq_sqrt hμ.le]
  have heq : μ ^ k * gaussianEvenMoment (c * μ) k =
      (Real.sqrt μ)⁻¹ * gaussianEvenMoment c k := by
    calc
      μ ^ k * gaussianEvenMoment (c * μ) k =
          ∫ x : ℝ, μ ^ k * (x ^ (2 * k) * Real.exp (-(c * μ) * x ^ 2)) := by
        rw [gaussianEvenMoment, integral_const_mul]
      _ = ∫ x : ℝ, (Real.sqrt μ * x) ^ (2 * k) *
          Real.exp (-c * (Real.sqrt μ * x) ^ 2) := by
        congr 1
        funext x
        rw [mul_pow, hpow]
        have he : -c * (Real.sqrt μ * x) ^ 2 = -(c * μ) * x ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hμ.le]
          ring
        rw [he]
        ring
      _ = (Real.sqrt μ)⁻¹ * gaussianEvenMoment c k := by
        simpa only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul, gaussianEvenMoment]
          using Measure.integral_comp_mul_left
            (fun x : ℝ => x ^ (2 * k) * Real.exp (-c * x ^ 2)) (Real.sqrt μ)
  calc
    gaussianEvenMoment (c * μ) k =
        (μ ^ k)⁻¹ * (μ ^ k * gaussianEvenMoment (c * μ) k) := by
      rw [inv_mul_cancel_left₀ (pow_ne_zero _ hμ.ne')]
    _ = (μ ^ k)⁻¹ * ((Real.sqrt μ)⁻¹ * gaussianEvenMoment c k) := by rw [heq]
    _ = gaussianEvenMoment c k / (μ ^ k * Real.sqrt μ) := by ring

/-- Paper: app:proof-single-gap (Appendix C.2), the leading Gaussian
integral has the exact constant required by Corollary.
-/
theorem gaussianEvenMomentZero (c : ℝ) :
    gaussianEvenMoment c 0 = Real.sqrt (Real.pi / c) := by
  simpa only [gaussianEvenMoment, mul_zero, pow_zero, one_mul] using integral_gaussian c

end LambertDigits.Pairs.FixedGap
