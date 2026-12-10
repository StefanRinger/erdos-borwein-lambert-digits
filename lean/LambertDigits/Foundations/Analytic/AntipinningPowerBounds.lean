import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The explicit exponents in the arithmetic antipinning rate
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-antipin (Equation B.40), the exact exponent arithmetic. -/
theorem antipinningPowerProduct {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 4 : ℝ) * x ^ (-1 / 32 : ℝ) / x = x ^ (-9 / 32 : ℝ) := by
  have hmul : x ^ (3 / 4 : ℝ) * x ^ (-1 / 32 : ℝ) = x ^ (23 / 32 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [hmul, ← Real.rpow_sub_one hx.ne']
  norm_num

/-- Paper: eq:arith-antipin (Equation B.40), retain the small divisor-density
factor when dividing the entropy budget by its logarithmic denominator. -/
theorem antipinningProductRateBound {ν ρ wlog den : ℝ}
    (hν : 16 ≤ ν) (hρ : 0 ≤ ρ) (hρbound : ρ ≤ 2 * ν ^ (-1 / 32 : ℝ))
    (hlog : 0 ≤ wlog) (hlogbound : wlog ≤ 3 * Real.log (2 + ν))
    (hden : ν / 4 ≤ den) :
    ν ^ (3 / 4 : ℝ) * ρ * wlog / den ≤
      24 * ν ^ (-9 / 32 : ℝ) * Real.log (2 + ν) := by
  have hn : 0 < ν := by linarith
  have hm : 0 ≤ ν ^ (3 / 4 : ℝ) := Real.rpow_nonneg hn.le _
  have hnum : ν ^ (3 / 4 : ℝ) * ρ * wlog ≤
      (ν ^ (3 / 4 : ℝ) * (2 * ν ^ (-1 / 32 : ℝ))) *
        (3 * Real.log (2 + ν)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hρbound hm) hlogbound hlog
      (by positivity)
  have hnum0 : 0 ≤ ν ^ (3 / 4 : ℝ) * ρ * wlog := by positivity
  calc
    _ ≤ (ν ^ (3 / 4 : ℝ) * ρ * wlog) / (ν / 4) :=
      div_le_div_of_nonneg_left hnum0 (by positivity) hden
    _ ≤ ((ν ^ (3 / 4 : ℝ) * (2 * ν ^ (-1 / 32 : ℝ))) *
          (3 * Real.log (2 + ν))) / (ν / 4) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 24 * (ν ^ (3 / 4 : ℝ) * ν ^ (-1 / 32 : ℝ) / ν) *
          Real.log (2 + ν) := by ring
    _ = _ := by rw [antipinningPowerProduct hn]

/-- Paper: eq:arith-antipin (Equation B.40), the fourth-root expression
coming from the square root of the Poisson atom cap. -/
theorem poissonAtomCapSquareRoot {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.sqrt (2 / Real.sqrt μ) = Real.sqrt 2 * μ ^ (-1 / 4 : ℝ) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_eq_rpow (Real.sqrt μ), Real.sqrt_eq_rpow μ,
    ← Real.rpow_mul hμ]
  norm_num only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  rw [Real.rpow_neg hμ]
  ring

/-- Paper: eq:arith-antipin (Equation B.40), the literal lambda^(-1/4)
rate follows from the actual positive active Poisson mean. -/
theorem poissonAtomCapSquareRootBound {μ lam a : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hμ : a * lam ≤ μ) :
    Real.sqrt (2 / Real.sqrt μ) ≤
      Real.sqrt 2 * a ^ (-1 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) := by
  have hμpos : 0 < μ := (mul_pos ha hlam).trans_le hμ
  rw [poissonAtomCapSquareRoot hμpos.le]
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos ha hlam) hμ
    (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  rw [Real.mul_rpow ha.le hlam.le] at hp
  exact (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg 2)).trans_eq (by ring)

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.antipinningPowerProduct
#print axioms LambertDigits.Foundations.Analytic.antipinningProductRateBound
#print axioms LambertDigits.Foundations.Analytic.poissonAtomCapSquareRoot
#print axioms LambertDigits.Foundations.Analytic.poissonAtomCapSquareRootBound
