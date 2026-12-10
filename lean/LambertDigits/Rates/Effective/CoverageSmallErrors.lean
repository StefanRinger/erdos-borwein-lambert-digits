import LambertDigits.Rates.Effective.CoverageGain
import LambertDigits.Rates.Effective.ArithmeticTests

/-! # Finite small errors at the optimized budget scale

`thm:rate`. Every elementary source,
truncation and word boundary error is controlled uniformly by the
one arithmetic mass threshold, without any eventual witness.
-/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The arithmetic threshold implies the three polynomial size tests. -/
theorem arithmetic_scale_power_bounds (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    lambda d Y^3 ≤ (Y : ℝ) ∧ lambda d Y^2 ≤ (N d Y : ℝ) ∧
      lambda d Y ≤ (Y : ℝ) := by
  have hm := mass_ge_4096 d B Y hmass
  have hm1 : 1 ≤ lambda d Y := by linarith
  have hlog := (fourth_power_le_log_scale d Y hm).trans (log_le_self (Nat.cast_nonneg Y))
  have h34 : lambda d Y^3 ≤ lambda d Y^4 := pow_le_pow_right₀ hm1 (by decide : (3 : ℕ) ≤ 4)
  have hpoly : lambda d Y^3 ≤ 92 * lambda d Y^4 := by
    nlinarith [pow_nonneg (d.activeScale_pos (Y : ℝ)).le 4]
  have h3 := hpoly.trans hlog
  have h23 : lambda d Y^2 ≤ lambda d Y^3 := pow_le_pow_right₀ hm1 (by decide : (2 : ℕ) ≤ 3)
  have h13 : lambda d Y ≤ lambda d Y^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 (by decide : (1 : ℕ) ≤ 3)
  have hYN : (Y : ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  exact ⟨h3, (h23.trans h3).trans hYN, h13.trans h3⟩

/-- The arithmetic mass already makes the logarithmic mass exceed `exp 1`. -/
theorem nu_ge_exp_one_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : exp 1 ≤ nu d Y := by
  have hh := nu_ge_198 d B Y hmass
  linarith [exp_one_lt_three]

/-- The inverse active mass is dominated by the full corrected budget. -/
theorem inv_lambda_le_budget_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : exp 1 ≤ nu d Y) : 1 / lambda d Y ≤ budgetWeight (nu d Y) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hm := d.activeScale_pos (Y : ℝ)
  have hlog : nu d Y ≤ lambda d Y := log_le_self hm.le
  exact (one_div_le_one_div_of_le hn hlog).trans (inverse_le_budget_at hν).1

/-- Finite complete-count error at the literal coefficient `4`. -/
theorem meanTV_error_le_budget_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : exp 1 ≤ nu d Y) : 4 / lambda d Y^4 ≤ 4 * budgetWeight (nu d Y) := by
  have hW := inv_lambda_le_budget_at d Y hν
  have hm := d.activeScale_pos (Y : ℝ)
  have hm1 : 1 ≤ lambda d Y := by linarith [d.activeScale_ge_two (Y : ℝ)]
  have hp : lambda d Y ≤ lambda d Y^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 (by decide : (1 : ℕ) ≤ 4)
  have hh := (one_div_le_one_div_of_le hm hp).trans hW
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)

/-- The finite inverse word length has the corrected budget bound. -/
theorem inverse_ell_le_budget_at (d : MStarDataDiv a) (Y : ℕ)
    (hν : exp 1 ≤ nu d Y) : 1 / (ell d Y : ℝ) ≤ budgetWeight (nu d Y) :=
  (one_div_le_one_div_of_le (d.activeScale_pos (Y : ℝ)) (lambda_le_ell d Y)).trans
    (inv_lambda_le_budget_at d Y hν)

/-- The exact source modulus boundary is small at every larger active mass. -/
theorem Q_div_N_le_inv_lambda_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (Q d Y : ℝ) / (N d Y : ℝ) ≤ 1 / lambda d Y := by
  have hm := mass_ge_4096 d B Y hmass
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hm
  have hNnat : 3 ≤ N d Y := hY.trans (Y_le_N d Y)
  have hN1 : (1 : ℝ) ≤ N d Y := by exact_mod_cast (show 1 ≤ N d Y by omega)
  have hN0 : (0 : ℝ) < N d Y := by linarith
  have hmass0 := d.activeScale_pos (Y : ℝ)
  have hQ := modulus_eighth_bound d B Y hmass
  have hQsqrt : (Q d Y : ℝ) ≤ sqrt (N d Y : ℝ) := by
    rw [sqrt_eq_rpow]
    exact hQ.trans (rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2))
  have hmasssqrt : lambda d Y ≤ sqrt (N d Y : ℝ) :=
    (le_sqrt hmass0.le hN0.le).mpr (arithmetic_scale_power_bounds d B Y hmass).2.1
  have hprod := mul_le_mul hQsqrt hmasssqrt hmass0.le (sqrt_nonneg (N d Y : ℝ))
  apply (div_le_div_iff₀ hN0 hmass0).mpr
  nlinarith only [hprod, sq_sqrt hN0.le]

/-- Both source boundary terms fit the literal coefficient `2`. -/
theorem sourceBoundary_le_budget_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    ((Q d Y : ℝ) + (D d Y : ℝ)) / (N d Y : ℝ) ≤ 2 * budgetWeight (nu d Y) := by
  have hQ := Q_div_N_le_inv_lambda_of_mass d B Y hmass
  have hmassY := (arithmetic_scale_power_bounds d B Y hmass).2.2
  have hW := inv_lambda_le_budget_at d Y (nu_ge_exp_one_of_mass d B Y hmass)
  have hD : (0 : ℝ) < D d Y := Nat.cast_pos.mpr (D_pos d Y)
  have he : (D d Y : ℝ) / (N d Y : ℝ) = 1 / (Y : ℝ) := by
    unfold N
    push_cast
    field_simp
  have hInv := (one_div_le_one_div_of_le (d.activeScale_pos (Y : ℝ)) hmassY).trans hW
  rw [add_div, he]
  linarith

/-- The finite dyadic word boundary is controlled at every larger mass. -/
theorem wordBoundary_le_budget_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (ell d Y : ℝ) / (Y : ℝ) ≤ budgetWeight (nu d Y) := by
  have hpow := (arithmetic_scale_power_bounds d B Y hmass).1
  have hW := inv_lambda_le_budget_at d Y (nu_ge_exp_one_of_mass d B Y hmass)
  have hm := d.activeScale_pos (Y : ℝ)
  have hy : (0 : ℝ) < Y := (pow_pos hm 3).trans_le hpow
  have hell : (ell d Y : ℝ) ≤ lambda d Y^2 := Nat.floor_le (sq_nonneg _)
  have hbound : (ell d Y : ℝ) / (Y : ℝ) ≤ 1 / lambda d Y := by
    apply (div_le_div_iff₀ hy hm).mpr
    nlinarith [mul_le_mul_of_nonneg_right hell hm.le]
  exact hbound.trans hW

/-- The finite long-word frame meets its geometric scale condition. -/
theorem four_word_length_le_scale_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    4 * (ell d Y : ℝ) ≤ (Y : ℝ) := by
  have hm := mass_ge_4096 d B Y hmass
  have hpow := (arithmetic_scale_power_bounds d B Y hmass).1
  have hell : (ell d Y : ℝ) ≤ lambda d Y^2 := Nat.floor_le (sq_nonneg _)
  have hmul := mul_nonneg (show 0 ≤ lambda d Y - 4 by linarith) (sq_nonneg (lambda d Y))
  nlinarith

/-- `thm:rate`: all elementary finite error terms have their
literal corrected-budget coefficients above one common mass threshold.
-/
theorem arithmetic_small_errors_le_budget_of_mass (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    4 / lambda d Y^4 ≤ 4 * budgetWeight (nu d Y) ∧
      1 / nu d Y ≤ budgetWeight (nu d Y) ∧
      1 / (ell d Y : ℝ) ≤ budgetWeight (nu d Y) ∧
      ((Q d Y : ℝ) + (D d Y : ℝ)) / (N d Y : ℝ) ≤ 2 * budgetWeight (nu d Y) ∧
      (ell d Y : ℝ) / (Y : ℝ) ≤ budgetWeight (nu d Y) := by
  have hν := nu_ge_exp_one_of_mass d B Y hmass
  exact ⟨meanTV_error_le_budget_at d Y hν, (inverse_le_budget_at hν).1,
    inverse_ell_le_budget_at d Y hν, sourceBoundary_le_budget_of_mass d B Y hmass,
    wordBoundary_le_budget_of_mass d B Y hmass⟩

#print axioms arithmetic_scale_power_bounds
#print axioms nu_ge_exp_one_of_mass
#print axioms inv_lambda_le_budget_at
#print axioms meanTV_error_le_budget_at
#print axioms inverse_ell_le_budget_at
#print axioms Q_div_N_le_inv_lambda_of_mass
#print axioms sourceBoundary_le_budget_of_mass
#print axioms wordBoundary_le_budget_of_mass
#print axioms four_word_length_le_scale_of_mass
#print axioms arithmetic_small_errors_le_budget_of_mass
end LambertDigits.Rates.Effective
