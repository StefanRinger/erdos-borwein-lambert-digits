import LambertDigits.Rates.Pisot.ArithmeticBalance
import LambertDigits.Rates.Effective.CoverageSmallErrors

/-! # Explicit scalar thresholds for the Pisot word balance

`thm:rate-pisot`: every threshold below is a literal term in the
given numerical constants. The bounds hold at every larger mass.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- The two logarithms in the cubic Pisot balance have an explicit
inverse-power majorant, obtained from the exponential series. -/
theorem log_budget_majorant {x : ℝ} (hx : 1 ≤ x) :
    log x * budgetWeight x ≤
      (8 / budgetExponent ^ 2) * x ^ (-(budgetExponent / 2)) := by
  have hx0 : 0 < x := by linarith
  have hp := budgetExponent_pos
  have hh := log_pow_le_factorial_rpow hx (half_pos hp) 2
  have hlog : (log x) ^ 2 ≤ (8 / budgetExponent ^ 2) * x ^ (budgetExponent / 2) := by
    have hc : (Nat.factorial 2 : ℝ) * (budgetExponent / 2) ^ (-((2 : ℕ) : ℝ)) =
        8 / budgetExponent ^ 2 := by
      norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat, mul_one]
      rw [rpow_neg (half_pos hp).le, rpow_two]
      field_simp
      <;> ring
    rwa [hc] at hh
  have hmul := mul_le_mul_of_nonneg_left hlog (rpow_nonneg hx0.le (-budgetExponent))
  have he : x ^ (-budgetExponent) * x ^ (budgetExponent / 2) =
      x ^ (-(budgetExponent / 2)) := by
    rw [← rpow_add hx0]
    congr 1
    ring
  calc
    _ = x ^ (-budgetExponent) * (log x) ^ 2 := by unfold budgetWeight; ring
    _ ≤ x ^ (-budgetExponent) * ((8 / budgetExponent ^ 2) * x ^ (budgetExponent / 2)) := hmul
    _ = _ := by rw [mul_left_comm, he]

/-- The threshold makes the cube of the good-dilation balance at most
`1/216`, including the two logarithmic factors. -/
def smallBalanceNuThreshold (Cstep C₀ : ℝ) : ℝ :=
  inversePowerThreshold (1728 * Cstep * C₀ / budgetExponent ^ 2) (budgetExponent / 2)

theorem log_budget_small_at {Cstep C₀ x : ℝ}
    (hCstep : 0 ≤ Cstep) (hC₀ : 0 ≤ C₀)
    (hx : smallBalanceNuThreshold Cstep C₀ ≤ x) :
    Cstep * C₀ * (log x * budgetWeight x) ≤ (1 / 216 : ℝ) := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hupper := mul_le_mul_of_nonneg_left (log_budget_majorant hx1) (mul_nonneg hCstep hC₀)
  have hi := inverse_power_le_one_of_threshold (half_pos budgetExponent_pos) hx
  have hid : Cstep * C₀ * ((8 / budgetExponent ^ 2) * x ^ (-(budgetExponent / 2))) =
      (1728 * Cstep * C₀ / budgetExponent ^ 2 * x ^ (-(budgetExponent / 2))) / 216 := by ring
  exact hupper.trans (by rw [hid]; exact div_le_div_of_nonneg_right hi (by norm_num))

/-- One logarithmic-mass threshold for the cutoff, gap, balance and
name residual. It uses no asymptotic witness. -/
def pisotWordNuThreshold (C θ K C₀ A B : ℝ) : ℝ :=
  max (exp 1)
    (max (2 * pisotStepConstant C θ K + 1)
      (max (2 * pisotStepConstant C θ K * (4 * A + B))
        (max (smallBalanceNuThreshold (pisotStepConstant C θ K) C₀)
          (weightedBudgetThreshold 1))))

/-- The full natural-scale mass threshold includes the supplied
arithmetic mean-budget threshold and the existing explicit counting tests. -/
def pisotNaturalMassThreshold {a : ℕ} (d : MStarDataDiv a)
    (C θ K C₀ A B mass : ℝ) : ℝ :=
  max mass (max (arithmeticMassThreshold d 2)
    (exp (pisotWordNuThreshold C θ K C₀ A B)))

theorem nu_ge_pisotWordThreshold {a : ℕ} (d : MStarDataDiv a)
    (C θ K C₀ A B mass : ℝ) (Y : ℕ)
    (hmass : pisotNaturalMassThreshold d C θ K C₀ A B mass ≤ lambda d Y) :
    pisotWordNuThreshold C θ K C₀ A B ≤ nu d Y := by
  have he : exp (pisotWordNuThreshold C θ K C₀ A B) ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hh := log_le_log (exp_pos _) he
  simpa only [log_exp, nu, activeNu] using hh

/-- A fixed elementary exponential-series bound, valid at every
logarithmic active mass beyond the original arithmetic threshold. -/
theorem nu_cube_le_lambda_of_mass {a : ℕ} (d : MStarDataDiv a) (Y : ℕ)
    (hmass : arithmeticMassThreshold d 2 ≤ lambda d Y) :
    (nu d Y) ^ 3 ≤ lambda d Y := by
  have hn := nu_ge_198 d 2 Y hmass
  have he := pow_div_factorial_le_exp (nu d Y) (by linarith : 0 ≤ nu d Y) 4
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at he
  have hexp : exp (nu d Y) = lambda d Y := exp_log (d.activeScale_pos (Y : ℝ))
  rw [hexp] at he
  have hp := mul_nonneg (show 0 ≤ nu d Y - 24 by linarith)
    (pow_nonneg (show 0 ≤ nu d Y by linarith) 3)
  nlinarith only [he, hp]

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.log_budget_majorant
#print axioms LambertDigits.Pisot.Rates.log_budget_small_at
#print axioms LambertDigits.Pisot.Rates.nu_ge_pisotWordThreshold
#print axioms LambertDigits.Pisot.Rates.nu_cube_le_lambda_of_mass
