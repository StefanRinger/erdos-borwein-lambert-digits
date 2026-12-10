import LambertDigits.PrimeInputs.LargeHeightMellin
import LambertDigits.PrimeInputs.LargeHeightEulerLog
import LambertDigits.PrimeInputs.LargeHeightGammaIntegral

/-!
# Mellin inversion of the smoothed logarithmic Euler series

Algebraic identification of the L-series with the canonical Euler log
carries twist n^(it) with sign s-it. Vertical Gamma integrability has
already been discharged here by the Gamma component.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The archimedean phase agrees with Mathlib's complex power
at positive natural arguments. -/
theorem archPhase_eq_cpow (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    archPhase t n = (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) :=
    (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [Complex.cpow_def_of_ne_zero hnc, hlog]
  unfold archPhase
  congr 1
  push_cast
  ring

/-- Exact identification including the totalized zero term. -/
theorem l_series_log_euler_coeff_eq_euler_log {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) :
    LSeries (logEulerCoeff χ t) s = eulerLog χ (1 + s - (t : ℂ) * Complex.I) := by
  rw [LSeries, eulerLog, LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    logEulerCoeff, eulerLogCoeff, archPhase_eq_cpow t hn,
    Complex.cpow_sub _ _ hnc, Complex.cpow_add _ _ hnc, Complex.cpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  push_cast
  ring

/-- A smoothed endpoint is exactly the convergent Mellin integral on
every line 0<σ≤1. This theorem has no additional analytic assumption. -/
theorem expEulerSum_eq_mellin_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY : 0 < Y) :
    (∑' n : ℕ, logEulerCoeff χ t n * (Real.exp (-(n : ℝ) / Y) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, (Y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) *
          Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
          eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)) := by
  simpa only [l_series_log_euler_coeff_eq_euler_log] using
    expSum_eq_mellin_integral (norm_log_euler_coeff_le χ t) hσ hY
      (Gamma_verticalIntegrable_of_pos_le_one hσ hσ1)

#print axioms l_series_log_euler_coeff_eq_euler_log
#print axioms expEulerSum_eq_mellin_integral

end LambertDigits.PrimeInputs
