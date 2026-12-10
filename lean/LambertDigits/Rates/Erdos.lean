import LambertDigits.Rates.RankinDensity
import LambertDigits.Rates.UpperRankinProduct
import LambertDigits.Arithmetic.Model.DivisorDensityPeriodic

/-!
# Effective Erdős divisor-density bound

The table-free estimate has the explicit constant `10.2`. The two Euler products are kept
together until the final choice of the Rankin parameter.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Rates

theorem rankin_lower_factor_identity {l : ℝ} (hl : 0 < l) :
    Real.exp (-(erdosRankinParameter * Real.log l) * Real.log (erdosRankinParameter / 2)) / l =
      Real.exp (-(erdosRankinParameter * Real.log l) * Real.log erdosRankinParameter) := by
  have hz : 0 < erdosRankinParameter := by linarith [erdosRankinParameter_bounds.1]
  rw [Real.log_div hz.ne' (by norm_num)]
  have heq : -(erdosRankinParameter * Real.log l) * (Real.log erdosRankinParameter - Real.log 2) =
      -(erdosRankinParameter * Real.log l) * Real.log erdosRankinParameter + Real.log l := by
    nlinarith [congrArg (fun t : ℝ => t * Real.log l) erdosRankinParameter_mul_log_two]
  rw [heq, Real.exp_add, Real.exp_log hl, mul_div_cancel_right₀ _ hl.ne']

theorem rankin_decay_identity {l : ℝ} (hl : 0 < l) :
    Real.exp (-(erdosRankinParameter * Real.log l) * Real.log erdosRankinParameter) *
      l ^ (erdosRankinParameter - 1) = l ^ (-fordExponent) := by
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hl, ← Real.exp_add]
  congr 1
  unfold fordExponent
  ring

theorem upperRankin_coefficient_le :
    ((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - erdosRankinParameter) / (2 - erdosRankinParameter)) ≤
      (177 / 100 : ℝ) * (37 / 50) / (11 / 20) := by
  have hden : (11 / 20 : ℝ) ≤ 2 - erdosRankinParameter := by
    linarith [erdosRankinParameter_bounds.2]
  have hnum := mul_le_mul_of_nonneg_left erdos_two_rpow_bound
    (by norm_num : (0 : ℝ) ≤ 177 / 100)
  exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)

/-- Joint assembly of the two Rankin contributions before applying
the Mertens product estimate. -/
theorem divisorDensity_le_jointRankin {D : ℕ} (hD : 3 ≤ D) :
    LambertDigits.Arithmetic.Model.divisorDensity D ≤
      Real.exp (-(erdosRankinParameter * Real.log (Real.log D)) * Real.log erdosRankinParameter) *
        (primeEulerProduct D) ^ (erdosRankinParameter - 1) *
        (((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - erdosRankinParameter) /
          (2 - erdosRankinParameter)) + 2 * (Real.log 4 + (Real.exp 1)⁻¹)) := by
  let z := erdosRankinParameter
  let y := z / 2
  let k := z * Real.log (Real.log D)
  have hz1 : 1 < z := by dsimp [z]; linarith [erdosRankinParameter_bounds.1]
  have hz2 : z < 2 := by dsimp [z]; linarith [erdosRankinParameter_bounds.2]
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  have hD2 : 2 ≤ D := by omega
  have hl : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hmain := divisorDensity_le_completeRankin (by omega : 1 ≤ D) hz1 hz2 hy0 hy1 k
  have hupper := rankinEulerProduct_upper_bound hD2 (by linarith : 0 ≤ z)
    (by dsimp [z]; exact erdosRankinParameter_bounds.2.le)
  have hdiv := octave_factorWeight_sum_le hy0.le hy1.le hD2
  have hpair := lowerRankinProductPair_le hy0.le hy1.le D
  have hmean : 0 ≤ 2 * (Real.log 4 + (Real.exp 1)⁻¹) / Real.log D := by positivity
  have hlower : (∑ d ∈ Ioc (D / 2) D, factorWeight y d / d) * rankinEulerProduct y D ≤
      (2 * (Real.log 4 + (Real.exp 1)⁻¹) / Real.log D) *
        (primeEulerProduct D) ^ (z - 1) := by
    have h := mul_le_mul_of_nonneg_right hdiv (rankinEulerProduct_pos (by linarith : y < 2) D).le
    have heq : 2 * y - 1 = z - 1 := by dsimp [y]; ring
    rw [heq] at hpair
    calc
      _ ≤ ((2 * (Real.log 4 + (Real.exp 1)⁻¹) / Real.log D) * factorEulerProduct y D) *
          rankinEulerProduct y D := h
      _ = (2 * (Real.log 4 + (Real.exp 1)⁻¹) / Real.log D) *
          (factorEulerProduct y D * rankinEulerProduct y D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair hmean
  have htrans := add_le_add (mul_le_mul_of_nonneg_left hupper (Real.exp_pos (-k * Real.log z)).le)
    (mul_le_mul_of_nonneg_left hlower (Real.exp_pos (-k * Real.log y)).le)
  have hfirst := hmain.trans (by simpa only [mul_assoc] using htrans)
  have hid := rankin_lower_factor_identity hl
  change Real.exp (-k * Real.log y) / Real.log D = Real.exp (-k * Real.log z) at hid
  apply hfirst.trans_eq
  calc
    _ = Real.exp (-k * Real.log z) *
        ((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - z) / (2 - z)) *
          (primeEulerProduct D) ^ (z - 1) +
        (Real.exp (-k * Real.log y) / Real.log D) *
          (2 * (Real.log 4 + (Real.exp 1)⁻¹)) * (primeEulerProduct D) ^ (z - 1) := by ring
    _ = _ := by rw [hid]; dsimp only [k, z]; ring

/-- The explicit estimate above the completely elementary logarithmic threshold. -/
theorem divisorDensity_le_effective_erdos_large {D : ℕ} (hD : 3 ≤ D)
    (hlog : 100 ≤ Real.log D) :
    LambertDigits.Arithmetic.Model.divisorDensity D ≤ (51 / 5 : ℝ) * (Real.log D) ^ (-fordExponent) := by
  have hl : 0 < Real.log (D : ℝ) := by linarith
  have hz : 0 ≤ erdosRankinParameter - 1 := by linarith [erdosRankinParameter_bounds.1]
  have hPi := Real.rpow_le_rpow (primeEulerProduct_pos D).le
    (primeEulerProduct_le_three_log hlog) hz
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hl.le] at hPi
  have hPibound : (primeEulerProduct D) ^ (erdosRankinParameter - 1) ≤
      (41 / 25 : ℝ) * (Real.log D) ^ (erdosRankinParameter - 1) :=
    hPi.trans (mul_le_mul_of_nonneg_right erdos_three_rpow_bound (by positivity))
  have hbracket :
      ((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - erdosRankinParameter) / (2 - erdosRankinParameter)) +
        2 * (Real.log 4 + (Real.exp 1)⁻¹) ≤
      (177 / 100 : ℝ) * (37 / 50) / (11 / 20) + 19 / 5 :=
    add_le_add upperRankin_coefficient_le erdos_mean_constant_le
  have hbracket0 : 0 ≤
      ((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - erdosRankinParameter) / (2 - erdosRankinParameter)) +
        2 * (Real.log 4 + (Real.exp 1)⁻¹) := by
    have hden : 0 < 2 - erdosRankinParameter := by linarith [erdosRankinParameter_bounds.2]
    positivity
  have hw : 0 ≤ Real.exp (-(erdosRankinParameter * Real.log (Real.log D)) *
      Real.log erdosRankinParameter) := (Real.exp_pos _).le
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hPibound hw) hbracket hbracket0 (by positivity)
  have hmain := (divisorDensity_le_jointRankin hD).trans h
  have hid := rankin_decay_identity hl
  have heq :
      Real.exp (-(erdosRankinParameter * Real.log (Real.log D)) * Real.log erdosRankinParameter) *
        ((41 / 25 : ℝ) * (Real.log D) ^ (erdosRankinParameter - 1)) *
          ((177 / 100 : ℝ) * (37 / 50) / (11 / 20) + 19 / 5) =
      ((41 / 25 : ℝ) * ((177 / 100) * (37 / 50) / (11 / 20) + 19 / 5)) *
        (Real.log D) ^ (-fordExponent) := by
    rw [← hid]
    ring
  rw [heq] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right erdos_constant_rational_bound (by positivity))

/-- Using a table-free estimate: the actual
divisor density is at most `10.2 * (log D)^(-δ_F)` for every `D ≥ 3`. -/
theorem divisorDensity_le_effective_erdos {D : ℕ} (hD : 3 ≤ D) :
    LambertDigits.Arithmetic.Model.divisorDensity D ≤ (51 / 5 : ℝ) * (Real.log D) ^ (-fordExponent) := by
  by_cases hlog : 100 ≤ Real.log (D : ℝ)
  · exact divisorDensity_le_effective_erdos_large hD hlog
  · have hl3 : Real.log 3 ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hD)
    have hl1 : 1 ≤ Real.log (D : ℝ) := by linarith [erdos_log_three_lower]
    have hl : 0 < Real.log (D : ℝ) := by linarith
    have hsmall := small_log_rpow_ford_le_two hl1 (le_of_not_ge hlog)
    apply (LambertDigits.Arithmetic.Model.divisor_density_le_one D).trans
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _), one_mul]
    linarith

end LambertDigits.Rates
