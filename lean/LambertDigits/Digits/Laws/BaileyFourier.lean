import LambertDigits.Digits.Laws.BaileyCrandall
import LambertDigits.Digits.Laws.MeanComparison

/-! # Fourier contradiction for the Bailey–Crandall sequence -/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable def ebPhase (d : ℕ) : ℂ :=
  phaseChar ((2 : ℝ)^d * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)

noncomputable def bcPhase (d : ℕ) : ℂ := phaseChar (baileyCrandall d)

/-- Pointwise error with an explicit constant; d=0 is treated separately. -/
theorem bcPhase_error_le (d : ℕ) :
    ‖bcPhase d - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) * ebPhase d‖ ≤
      2*Real.pi/(2 : ℝ)^d := by
  have hfract (y : ℝ) : phaseChar (Int.fract y) = phaseChar y := by
    simpa only [Int.cast_one, one_mul] using phaseChar_int_mul_fract (1 : ℤ) y
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [bcPhase, baileyCrandall, baileyCrandallValue, ebPhase,
      Icc_eq_empty (by decide : ¬(1 : ℕ) ≤ 0), sum_empty, Int.fract_zero,
      phaseChar_zero, pow_zero, one_mul, ← phaseChar_add, neg_add_cancel, sub_self,
      norm_zero, div_one]
    positivity
  let E : ℝ := LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2
  have hbase : phaseChar ((2 : ℝ)^d * E - E - 1) =
      phaseChar (-E) * phaseChar ((2 : ℝ)^d * E) := by
    have heq : (2 : ℝ)^d * E - E - 1 = (-E + (2 : ℝ)^d * E) + ((-1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, phaseChar_add_intCast, phaseChar_add]
  change ‖phaseChar (Int.fract (baileyCrandallValue d)) -
    phaseChar (-E) * phaseChar ((2 : ℝ)^d * E)‖ ≤ _
  rw [hfract, baileyCrandallValue_eq]
  change ‖phaseChar ((2 : ℝ)^d * E - E - 1 + bcError d) -
    phaseChar (-E) * phaseChar ((2 : ℝ)^d * E)‖ ≤ _
  rw [← hbase]
  have hbd := bcError_bounds hd
  calc
    _ ≤ 2*Real.pi*|bcError d| := by
      simpa only [add_sub_cancel_left] using
        norm_phaseChar_sub_le ((2 : ℝ)^d * E - E - 1 + bcError d)
          ((2 : ℝ)^d * E - E - 1)
    _ ≤ 2*Real.pi*(1/(2 : ℝ)^d) := by
      rw [abs_of_pos hbd.1]
      exact mul_le_mul_of_nonneg_left hbd.2.le (by positivity)
    _ = _ := by ring

private theorem sum_inverse_pow_two_Icc_le_two (N : ℕ) :
    (∑ d ∈ Icc 1 N, (1 : ℝ)/(2 : ℝ)^d) ≤ 2 := by
  calc
    _ ≤ ∑ d ∈ range (N+1), (1 : ℝ)/(2 : ℝ)^d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr (by have h := (mem_Icc.mp hd).2; omega)
      · intro d _ _
        positivity
    _ = ∑ d ∈ range (N+1), (1/2 : ℝ)^d := by simp only [one_div, inv_pow]
    _ ≤ 2 := sum_geometric_two_le (N+1)

/-- Explicit error of the ordinary average under rotation by -E. -/
theorem bc_cesaroMean_error_le (N : ℕ) :
    ‖cesaroMeanFromOne bcPhase N - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) *
      cesaroMeanFromOne ebPhase N‖ ≤ 4*Real.pi/(N : ℝ) := by
  have heq : cesaroMeanFromOne bcPhase N - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) *
      cesaroMeanFromOne ebPhase N =
      (∑ d ∈ Icc 1 N, (bcPhase d - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)*ebPhase d)) /
        (N : ℂ) := by
    simp only [cesaroMeanFromOne, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  rw [heq, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ d ∈ Icc 1 N,
        ‖bcPhase d - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)*ebPhase d‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N, 2*Real.pi/(2 : ℝ)^d :=
      sum_le_sum (fun d _ => bcPhase_error_le d)
    _ = 2*Real.pi*(∑ d ∈ Icc 1 N, (1 : ℝ)/(2 : ℝ)^d) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ 4*Real.pi := by
      have hh := mul_le_mul_of_nonneg_left (sum_inverse_pow_two_Icc_le_two N)
        (by positivity : 0 ≤ 2*Real.pi)
      linarith

theorem bc_cesaroMean_error_tendsto_zero :
    Tendsto (fun N => cesaroMeanFromOne bcPhase N -
      phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) * cesaroMeanFromOne ebPhase N)
      atTop (𝓝 0) := by
  exact squeeze_zero_norm bc_cesaroMean_error_le
    (tendsto_const_div_atTop_nhds_zero_nat (4*Real.pi))

/-- Corollary: mere failure of convergence to zero of the logarithmic
E average excludes convergence to zero of the ordinary Bailey–Crandall
average. The required sum runs exactly over `1 ≤ d ≤ N`.
-/
theorem baileyCrandall_cesaro_not_tendsto_zero
    (h : ¬ Tendsto (logMean (fun m =>
      phaseChar ((2 : ℝ)^m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0)) :
    ¬ Tendsto (fun N : ℕ =>
      (∑ d ∈ Icc 1 N, phaseChar (baileyCrandall d))/(N : ℂ)) atTop (𝓝 0) := by
  intro hbc
  change Tendsto (cesaroMeanFromOne bcPhase) atTop (𝓝 0) at hbc
  have hrot := phaseChar_ne_zero (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
  have hh := (hbc.sub bc_cesaroMean_error_tendsto_zero).const_mul
    (phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))⁻¹
  have he : Tendsto (cesaroMeanFromOne ebPhase) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero, mul_zero, ← mul_assoc,
      inv_mul_cancel₀ hrot, one_mul] using hh
  exact h (complex_logMean_of_cesaroMeanFromOne ebPhase
    (fun n => (norm_phaseChar _).le) he)

/-- Explicit logarithmic Fourier error. -/
theorem bc_logMean_error_le {N : ℕ} (hN : 2 ≤ N) :
    ‖logMean bcPhase N - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) *
      logMean ebPhase N‖ ≤ 4*Real.pi/Real.log N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have heq : logMean bcPhase N - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) *
      logMean ebPhase N =
      (∑ d ∈ Icc 1 N, ((bcPhase d -
        phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)*ebPhase d)/(d : ℂ))) /
          (Real.log N : ℂ) := by
    simp only [logMean, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ‖(bcPhase d -
        phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)*ebPhase d)/(d : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N,
        ‖bcPhase d - phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)*ebPhase d‖ := by
      apply sum_le_sum
      intro d hd
      rw [norm_div, Complex.norm_natCast]
      apply div_le_self (norm_nonneg _)
      exact_mod_cast (mem_Icc.mp hd).1
    _ ≤ ∑ d ∈ Icc 1 N, 2*Real.pi/(2 : ℝ)^d :=
      sum_le_sum (fun d _ => bcPhase_error_le d)
    _ = 2*Real.pi*(∑ d ∈ Icc 1 N, (1 : ℝ)/(2 : ℝ)^d) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ 4*Real.pi := by
      have hh := mul_le_mul_of_nonneg_left (sum_inverse_pow_two_Icc_le_two N)
        (by positivity : 0 ≤ 2*Real.pi)
      linarith

theorem bc_logMean_error_tendsto_zero :
    Tendsto (fun N => logMean bcPhase N -
      phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) * logMean ebPhase N)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ => 4*Real.pi/Real.log N) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact bc_logMean_error_le hN
  · simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      LambertDigits.Averages.tendsto_log_natCast_atTop.inv_tendsto_atTop.const_mul (4*Real.pi)

/-- The logarithmic Bailey–Crandall Fourier average also fails to tend
to zero; existence of a limit is not assumed. -/
theorem baileyCrandall_log_not_tendsto_zero
    (h : ¬ Tendsto (logMean (fun m =>
      phaseChar ((2 : ℝ)^m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0)) :
    ¬ Tendsto (logMean (fun d => phaseChar (baileyCrandall d))) atTop (𝓝 0) := by
  intro hbc
  change Tendsto (logMean bcPhase) atTop (𝓝 0) at hbc
  have hrot := phaseChar_ne_zero (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
  have hh := (hbc.sub bc_logMean_error_tendsto_zero).const_mul
    (phaseChar (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))⁻¹
  have he : Tendsto (logMean ebPhase) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero, mul_zero, ← mul_assoc,
      inv_mul_cancel₀ hrot, one_mul] using hh
  exact h he

end LambertDigits.Digits.Laws
