import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionExponent
import LambertDigits.Transcendence.LinearForms.ExtrapolationThreshold

/-! # Real growth and perturbation budgets of analytic extrapolation

The analytic
functions themselves are handled in separate modules.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem cw_scale_one_le (ν n : ℕ) (B : ℝ) (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    1 ≤ cwScale ν n B := by
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hνr) (cw_weight_one_le hB)

theorem cw_analytic_T_le_scale (d ν : ℕ) (B : ℝ)
    (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).T : ℝ) ≤ cwScale ν 7 B := by
  have hW := cw_weight_one_le hB
  have hmul := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ (ν : ℝ) ^ 7 by positivity)
  simp only [mul_one] at hmul
  have hp := cw_pow_six_le_seven ν hν
  simpa only [cwParameters, Nat.cast_pow, cwScale, mul_one] using hp.trans hmul

theorem cw_analytic_outer_polynomial_budget (d ν : ℕ) (B : ℝ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).M : ℝ) *
        (6 * (cwParameters d ν B).S + 2 * (cwParameters d ν B).R + 1) ≤
      360 * (d : ℝ) * cwScale ν 7 B := by
  let P := cwParameters d ν B
  have hR : (0 : ℝ) ≤ P.R := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ P.M := Nat.cast_nonneg _
  have hinner : 6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1 ≤
      6 * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1) := by linarith
  calc
    _ ≤ (P.M : ℝ) * (6 * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hinner hM
    _ = 6 * ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by ring
    _ ≤ 6 * (60 * (d : ℝ) * cwScale ν 7 B) :=
      mul_le_mul_of_nonneg_left (cw_budget_MSR d ν B hν hB) (by norm_num)
    _ = _ := by ring

/-- The exact raw outer sum bound costs C X with C independent of ν and B. -/
theorem cw_analytic_outer_sum_budget (d ν : ℕ) (B a A : ℝ)
    (hν : 2 ≤ ν) (hB0 : cwSeedHeightThreshold d ν 1 ≤ B) (hA : 0 ≤ A) :
    let P := cwParameters d ν B
    let X := cwScale ν 7 B
    ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * Real.exp (a * X) *
        (P.T.factorial : ℝ) *
        Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) *
        (2 * (P.L : ℝ) * B) ^ P.T * Real.exp (12 * A * (P.L : ℝ) * (P.S : ℝ)) ≤
      Real.exp ((a + 360 * (d : ℝ) + 24 * A + 5) * X) := by
  let P := cwParameters d ν B
  let X := cwScale ν 7 B
  change ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * Real.exp (a * X) *
      (P.T.factorial : ℝ) *
      Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) *
      (2 * (P.L : ℝ) * B) ^ P.T * Real.exp (12 * A * (P.L : ℝ) * (P.S : ℝ)) ≤ _
  obtain ⟨hB, _hOne, hfact, hfixed, hcols⟩ := cw_seed_threshold_bounds d ν 1 B hB0
  have hN : ((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) ≤ Real.exp (2 * X) :=
    cw_seed_columns_le_exp d ν B hν hB hcols
  have hf : (P.T.factorial : ℝ) ≤ Real.exp X :=
    hfact.trans (cw_B_le_exp_scale ν B hν hB)
  have hp : Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) ≤
      Real.exp (360 * (d : ℝ) * X) :=
    Real.exp_le_exp.mpr (cw_analytic_outer_polynomial_budget d ν B hν hB)
  have hfreq : (2 * (P.L : ℝ) * B) ^ P.T ≤ Real.exp (2 * X) := by
    rw [mul_pow]
    calc
      _ ≤ Real.exp X * Real.exp X := mul_le_mul
        (hfixed.trans (cw_B_le_exp_scale ν B hν hB))
        (cw_B_pow_T_le_exp_scale d ν B hν hB) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp (12 * A * (P.L : ℝ) * (P.S : ℝ)) ≤ Real.exp (24 * A * X) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left (cw_budget_LS d ν B hν hB)
      (show 0 ≤ 12 * A by positivity)
    nlinarith
  calc
    _ ≤ Real.exp (2 * X) * Real.exp (a * X) * Real.exp X *
        Real.exp (360 * (d : ℝ) * X) * Real.exp (2 * X) * Real.exp (24 * A * X) := by
      apply mul_le_mul _ he (by positivity) (by positivity)
      apply mul_le_mul _ hfreq (by positivity) (by positivity)
      apply mul_le_mul _ hp (by positivity) (by positivity)
      apply mul_le_mul _ hf (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      ring

/-- The small exponential comparison remains in the unit range. -/
theorem cw_analytic_small_perturbation (ν : ℕ) (B : ℝ)
    (hν : 4 ≤ ν) (hB : 2 ≤ B) :
    12 * cwScale ν 7 B * Real.exp (-cwScale ν 9 B) ≤ 1 := by
  let X := cwScale ν 7 B
  let Y := cwScale ν 9 B
  have hX : 0 ≤ X := cw_scale_seven_nonneg ν B hB
  have hνr : (4 : ℝ) ≤ ν := by exact_mod_cast hν
  have hsq : (16 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
  have hYX : Y = (ν : ℝ) ^ 2 * X := by dsimp [X, Y, cwScale]; ring
  have hbig : 16 * X ≤ Y := by
    rw [hYX]
    exact mul_le_mul_of_nonneg_right hsq hX
  have hbound : 12 * X ≤ Real.exp Y := by
    linarith [Real.add_one_le_exp Y]
  calc
    _ ≤ Real.exp Y * Real.exp (-Y) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Absorbing the comparison factor 12 X exp(1) into thirteen additional X. -/
theorem cw_analytic_comparison_budget (C : ℝ) (ν : ℕ) (B : ℝ)
    (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    Real.exp (C * cwScale ν 7 B) * (12 * cwScale ν 7 B) * Real.exp 1 *
        Real.exp (-cwScale ν 9 B) ≤
      Real.exp ((C + 13) * cwScale ν 7 B - cwScale ν 9 B) := by
  let X := cwScale ν 7 B
  let Y := cwScale ν 9 B
  have hX : 1 ≤ X := cw_scale_one_le ν 7 B hν hB
  have hsmall : 12 * X ≤ Real.exp (12 * X) := by
    linarith [Real.add_one_le_exp (12 * X)]
  have hone : Real.exp 1 ≤ Real.exp X := Real.exp_le_exp.mpr hX
  calc
    _ ≤ Real.exp (C * X) * Real.exp (12 * X) * Real.exp X * Real.exp (-Y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul _ hone (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = _ := by
      simp only [← Real.exp_add]
      dsimp [X, Y]
      congr 1
      ring

/-- The quadratic reserve in ν halves the negative Y-exponent. -/
theorem cw_analytic_comparison_error_le (C : ℝ) (ν : ℕ) (B : ℝ)
    (hB : 2 ≤ B) (hν : 2 * (C + 13) ≤ (ν : ℝ) ^ 2) :
    Real.exp ((C + 13) * cwScale ν 7 B - cwScale ν 9 B) ≤
      Real.exp (-cwScale ν 9 B / 2) := by
  apply Real.exp_le_exp.mpr
  have hX := cw_scale_seven_nonneg ν B hB
  have hmul := mul_le_mul_of_nonneg_right hν hX
  have hYX : cwScale ν 9 B = (ν : ℝ) ^ 2 * cwScale ν 7 B := by unfold cwScale; ring
  rw [hYX]
  linarith

/-- The sum of ordinary Leibniz coefficients costs at most exp((1+|b|)X). -/
theorem cw_analytic_taylor_power_le (d ν m : ℕ) (B b : ℝ)
    (hν : 1 ≤ ν) (hB : 2 ≤ B) (hm : m ≤ (cwParameters d ν B).T) :
    (1 + |b|) ^ m ≤ Real.exp ((1 + |b|) * cwScale ν 7 B) := by
  have hbase : 1 + |b| ≤ Real.exp (1 + |b|) := by
    linarith [Real.add_one_le_exp (1 + |b|)]
  have hmT : (m : ℝ) ≤ (cwParameters d ν B).T := by exact_mod_cast hm
  have hmreal : (m : ℝ) ≤ cwScale ν 7 B :=
    hmT.trans (cw_analytic_T_le_scale d ν B hν hB)
  calc
    _ ≤ Real.exp (1 + |b|) ^ m := pow_le_pow_left₀ (by positivity) hbase m
    _ = Real.exp ((m : ℝ) * (1 + |b|)) := (Real.exp_nat_mul _ m).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg b])

/-- After the Leibniz sum, the one-third reserve required for Hermite remains. -/
theorem cw_analytic_taylor_error_budget (b : ℝ) (ν : ℕ) (B : ℝ)
    (hB : 2 ≤ B) (hν : 6 * (1 + |b|) ≤ (ν : ℝ) ^ 2) :
    Real.exp ((1 + |b|) * cwScale ν 7 B) * Real.exp (-cwScale ν 9 B / 2) ≤
      Real.exp (-cwScale ν 9 B / 3) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hX := cw_scale_seven_nonneg ν B hB
  have hmul := mul_le_mul_of_nonneg_right hν hX
  have hYX : cwScale ν 9 B = (ν : ℝ) ^ 2 * cwScale ν 7 B := by unfold cwScale; ring
  rw [hYX]
  linarith

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_scale_one_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_T_le_scale
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_outer_polynomial_budget
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_outer_sum_budget
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_small_perturbation
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_comparison_budget
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_comparison_error_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_taylor_power_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_taylor_error_budget
