import LambertDigits.Digits.Laws.Connection
import LambertDigits.Digits.Laws.FourierLimits
import LambertDigits.Digits.Laws.LimitTransfer

/-!
# Logarithmic Fourier limits at every integer frequency

This stronger conclusion supplements the independently established
nonnormality result. The finite residue class products are consistent;
their limits are connected to the original numbers using the explicit
series tail. Frequencies may also be zero or negative.
-/

open Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

/-- The uniform finite lower bound survives in the actual product limit. -/
theorem norm_fourierLimitMinus_ge (k : ℤ) :
    Real.exp (-(2 * Real.pi * |(k : ℝ)|)) ≤ ‖fourierLimitMinus k‖ :=
  ge_of_tendsto (tendsto_poissonMinus k).norm
    (Eventually.of_forall (fun R => norm_poissonMinus_ge R k))

theorem norm_fourierLimitTau_ge {π : MarkDensity} (hπ : marksDensities π) (k : ℤ) :
    Real.exp (-(8 * Real.pi * |(k : ℝ)|)) ≤ ‖fourierLimitTau π k‖ := by
  apply ge_of_tendsto (hπ.tendsto_poissonTau k).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  have h := norm_poissonTau_ge π R k (C := 4)
    (hπ.nonneg R hR) (by norm_num) (hπ.moment_le_four R hR)
  have heq : -(8 * Real.pi * |(k : ℝ)|) = -(2 * Real.pi * |(k : ℝ)| * 4) := by ring
  rw [heq]
  exact h

theorem qTwo_fourier_log_limit (hT : hitLawMinusLog) (k : ℤ) :
    Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo))))
      atTop (𝓝 (fourierLimitMinus k)) := by
  apply logMean_tendsto_of_finite_tests
    (a := fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo)))
    (f := fun R => testMinus R (thetaMinus R k))
    (P := fun R => poissonMinus R (thetaMinus R k))
    (C := 4 * Real.pi * |(k : ℝ)|)
  · positivity
  · exact tendsto_poissonMinus k
  · intro R hR
    exact logMean_tendsto_of_logMeanReal (hT R hR (thetaMinus R k))
  · intro R N _ hN
    have h := log_binary_fourier_error columnsMinus summable_columnsMinus
      (by norm_num : (0 : ℝ) ≤ 2) columnsMinus_prefix R N hN k
    simp only [binarySeries_columnsMinus, phase_finite_columnsMinus] at h
    convert h using 1 <;> ring

theorem erdosBorwein_two_fourier_log_limit {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMean (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (fourierLimitTau π k)) := by
  apply logMean_tendsto_of_finite_tests
    (a := fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))
    (f := fun R => testTau R (thetaTau R k))
    (P := fun R => poissonTau π R (thetaTau R k))
    (C := 16 * Real.pi * |(k : ℝ)|)
  · positivity
  · exact hπ.tendsto_poissonTau k
  · intro R hR
    exact logMean_tendsto_of_logMeanReal (hT R hR (thetaTau R k))
  · intro R N hR hN
    have h := log_binary_fourier_error columnsTau summable_columnsTau
      (by norm_num : (0 : ℝ) ≤ 8) columnsTau_prefix R N hN k
    simp only [binarySeries_columnsTau, phase_finite_columnsTau R hR] at h
    convert h using 1 <;> ring

theorem qTwo_fourier_logReal_limit (hT : hitLawMinusLog) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo))))
      atTop (𝓝 (fourierLimitMinus k)) :=
  logMeanReal_tendsto_of_logMean (qTwo_fourier_log_limit hT k)

theorem erdosBorwein_two_fourier_logReal_limit {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (fourierLimitTau π k)) :=
  logMeanReal_tendsto_of_logMean (erdosBorwein_two_fourier_log_limit hπ hT k)

theorem qTwo_fourier_log_limit_product (hT : hitLawMinusLog) (k : ℤ) :
    Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (betaMinus k j))) := by
  rw [(hasProd_exp_betaMinus k).tprod_eq]
  exact qTwo_fourier_log_limit hT k

theorem erdosBorwein_two_fourier_log_limit_product {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMean (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (betaTau π k j))) := by
  rw [(hπ.hasProd_exp_betaTau k).tprod_eq]
  exact erdosBorwein_two_fourier_log_limit hπ hT k

/-- The literal product formula over the derived exact integer marks.
The outer natural index `j` denotes column `j+1` in the paper. -/
theorem erdosBorwein_two_fourier_log_limit_integer_marks {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMean (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (∑' u : ℕ,
        (integerMarkDensity π hπ u : ℂ) *
          (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))) := by
  rw [← hπ.fourierLimitTau_eq_tprod k]
  exact erdosBorwein_two_fourier_log_limit hπ hT k

theorem erdosBorwein_two_fourier_logReal_limit_integer_marks {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (∑' u : ℕ,
        (integerMarkDensity π hπ u : ℂ) *
          (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))) :=
  logMeanReal_tendsto_of_logMean (erdosBorwein_two_fourier_log_limit_integer_marks hπ hT k)

end LambertDigits.Digits.Laws
