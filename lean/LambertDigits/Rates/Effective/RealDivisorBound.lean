import LambertDigits.Rates.Effective.RealDivisorDensity

/-! # The printed divisor estimate for every real cutoff

`lem:divisor-effective`. A small part of the
existing rational numerical margin absorbs the floor in the logarithm.
-/

noncomputable section
open Finset Filter Real LambertDigits.Rates
open scoped Classical Topology

namespace LambertDigits.Rates.Effective

/-- `lem:divisor-effective`: the existing
large-cutoff proof retains its unused rational margin before rounding to 10.2.
-/
theorem divisorDensity_le_tight_erdos_large {D : ℕ} (hD : 3 ≤ D)
    (hlog : 100 ≤ Real.log D) :
    LambertDigits.Arithmetic.Model.divisorDensity D ≤ (507 / 50 : ℝ) * (Real.log D) ^ (-fordExponent) := by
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
  exact hmain.trans (mul_le_mul_of_nonneg_right (by norm_num : ((41 / 25 : ℝ) * ((177 / 100) * (37 / 50) / (11 / 20) + 19 / 5)) ≤ 507 / 50) (by positivity))

/-- `lem:divisor-effective`: the elementary small-log estimate
also holds up to 101, which covers the entire floor transition.
-/
theorem small_log_rpow_ford_le_two_real {l : ℝ} (hl0 : 1 ≤ l) (hl1 : l ≤ 101) :
    l ^ fordExponent ≤ 2 := by
  have h0 := rpow_le_rpow (by linarith : 0 ≤ l) hl1 fordExponent_pos.le
  have h1 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 101)
    fordExponent_lt_one_tenth.le
  have h2 := rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 101)
    (by norm_num : (101 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have heq : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact h0.trans (h1.trans (h2.trans_eq heq))

/-- `lem:divisor-effective`: above the stated logarithmic
threshold, flooring costs at most the rational factor 201/200.
-/
theorem real_log_floor_comparison {D : ℝ} (hD : 3 ≤ D) (hlog : 101 ≤ log D) :
    100 ≤ log (⌊D⌋₊ : ℝ) ∧
      (log (⌊D⌋₊ : ℝ)) ^ (-fordExponent) ≤
        (201 / 200 : ℝ) * (log D) ^ (-fordExponent) := by
  have hD0 : 0 < D := by linarith
  have hd : 3 ≤ ⌊D⌋₊ := (Nat.le_floor_iff hD0.le).mpr (by exact_mod_cast hD)
  have hdR : (3 : ℝ) ≤ ⌊D⌋₊ := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ⌊D⌋₊ := by linarith
  have hfloor := Nat.lt_floor_add_one D
  have htwo : D ≤ 2 * (⌊D⌋₊ : ℝ) := by linarith
  have hlogUpper : log D ≤ log 2 + log (⌊D⌋₊ : ℝ) := by
    calc
      log D ≤ log (2 * (⌊D⌋₊ : ℝ)) := log_le_log hD0 htwo
      _ = log 2 + log (⌊D⌋₊ : ℝ) := log_mul (by norm_num) hd0.ne'
  have hl : 100 ≤ log (⌊D⌋₊ : ℝ) := by linarith [erdos_log_two_upper]
  have hl0 : 0 < log (⌊D⌋₊ : ℝ) := by linarith
  have hL0 : 0 < log D := by linarith
  have hmon : log (⌊D⌋₊ : ℝ) ≤ log D := log_le_log hd0 (Nat.floor_le hD0.le)
  have hq1 : 1 ≤ log D / log (⌊D⌋₊ : ℝ) := by
    apply (le_div_iff₀ hl0).mpr
    simpa only [one_mul] using hmon
  have hqUpper : log D / log (⌊D⌋₊ : ℝ) ≤ 101 / 100 := by
    apply (div_le_iff₀ hl0).mpr
    nlinarith [erdos_log_two_upper]
  have hqpow : (log D / log (⌊D⌋₊ : ℝ)) ^ fordExponent ≤ 201 / 200 := by
    calc
      _ ≤ (log D / log (⌊D⌋₊ : ℝ)) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow_of_exponent_le hq1 (by linarith [fordExponent_lt_one_tenth])
      _ = sqrt (log D / log (⌊D⌋₊ : ℝ)) := (sqrt_eq_rpow _).symm
      _ ≤ 201 / 200 := (sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have heq : (log (⌊D⌋₊ : ℝ)) ^ (-fordExponent) =
      (log D / log (⌊D⌋₊ : ℝ)) ^ fordExponent * (log D) ^ (-fordExponent) := by
    rw [div_rpow hL0.le hl0.le, rpow_neg hl0.le, rpow_neg hL0.le]
    field_simp [(rpow_pos_of_pos hL0 fordExponent).ne',
      (rpow_pos_of_pos hl0 fordExponent).ne']
  refine ⟨hl, ?_⟩
  rw [heq]
  exact mul_le_mul_of_nonneg_right hqpow (rpow_pos_of_pos hL0 _).le

/-- `lem:divisor-effective`: the literal
density bound with constant 10.2 holds for every real `D ≥ 3`.
-/
theorem realDivisorDensity_le_effective_erdos {D : ℝ} (hD : 3 ≤ D) :
    realDivisorDensity D ≤ (51 / 5 : ℝ) * (log D) ^ (-fordExponent) := by
  have hD0 : 0 < D := by linarith
  have hd : 3 ≤ ⌊D⌋₊ := (Nat.le_floor_iff hD0.le).mpr (by exact_mod_cast hD)
  have hlog1 : 1 ≤ log D := by
    have hh := log_le_log (by norm_num : (0 : ℝ) < 3) hD
    linarith [erdos_log_three_lower]
  by_cases hlog : 101 ≤ log D
  · obtain ⟨hfloorlog, hloss⟩ := real_log_floor_comparison hD hlog
    have hmain := divisorDensity_le_tight_erdos_large hd hfloorlog
    have hscale := mul_le_mul_of_nonneg_left hloss (by norm_num : (0 : ℝ) ≤ 507 / 50)
    have hconst : (507 / 50 : ℝ) * (201 / 200) ≤ 51 / 5 := by norm_num
    have hlast := mul_le_mul_of_nonneg_right hconst (rpow_pos_of_pos (by linarith : 0 < log D) (-fordExponent)).le
    change LambertDigits.Arithmetic.Model.divisorDensity ⌊D⌋₊ ≤ _
    calc
      _ ≤ (507 / 50 : ℝ) * (log (⌊D⌋₊ : ℝ)) ^ (-fordExponent) := hmain
      _ ≤ (507 / 50 : ℝ) * ((201 / 200) * (log D) ^ (-fordExponent)) := hscale
      _ ≤ (51 / 5 : ℝ) * (log D) ^ (-fordExponent) := by simpa only [mul_assoc] using hlast
  · have hsmall := small_log_rpow_ford_le_two_real hlog1 (le_of_not_ge hlog)
    apply (LambertDigits.Arithmetic.Model.divisor_density_le_one ⌊D⌋₊).trans
    rw [rpow_neg (by linarith : 0 ≤ log D), ← div_eq_mul_inv,
      le_div_iff₀ (rpow_pos_of_pos (by linarith : 0 < log D) _), one_mul]
    linarith

#print axioms divisorDensity_le_tight_erdos_large
#print axioms real_log_floor_comparison
#print axioms realDivisorDensity_le_effective_erdos

end LambertDigits.Rates.Effective
