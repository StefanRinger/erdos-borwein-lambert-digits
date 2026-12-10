import LambertDigits.Certificates.BaileyCrandallCircle
import LambertDigits.Digits.Laws.BaileyCrandall

/-!
# The vanishing Bailey–Crandall perturbation at every Fourier frequency

The existing exact series remainder is simply applied to arbitrary
integer frequencies. This gives the full rotated logarithmic limit
measure, including the Fourier contradiction at k = 1.
-/

open Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Certificates
open LambertDigits.Digits.Laws

noncomputable section

def bcFourierPhase (k : ℤ) (d : ℕ) : ℂ :=
  phaseChar ((k : ℝ) * baileyCrandall d)

def ebFourierPhase (k : ℤ) (d : ℕ) : ℂ :=
  phaseChar ((k : ℝ) * ((2 : ℝ) ^ d * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))

theorem bcFourierPhase_error_le (k : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    ‖bcFourierPhase k d -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) * ebFourierPhase k d‖ ≤
      2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ d := by
  let E : ℝ := LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2
  have hbase : phaseChar ((k : ℝ) * ((2 : ℝ) ^ d * E - E - 1)) =
      phaseChar ((k : ℝ) * (-E)) * phaseChar ((k : ℝ) * ((2 : ℝ) ^ d * E)) := by
    have heq : (k : ℝ) * ((2 : ℝ) ^ d * E - E - 1) =
        ((k : ℝ) * (-E) + (k : ℝ) * ((2 : ℝ) ^ d * E)) + ((-k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, phaseChar_add_intCast, phaseChar_add]
  change ‖phaseChar ((k : ℝ) * baileyCrandall d) -
    phaseChar ((k : ℝ) * (-E)) * phaseChar ((k : ℝ) * ((2 : ℝ) ^ d * E))‖ ≤ _
  rw [baileyCrandall_eq_fract, phaseChar_int_mul_fract, ← hbase]
  have hb := bcError_bounds hd
  have hp := norm_phaseChar_sub_le
    ((k : ℝ) * ((2 : ℝ) ^ d * E - E - 1 + bcError d))
    ((k : ℝ) * ((2 : ℝ) ^ d * E - E - 1))
  have heq : (k : ℝ) * ((2 : ℝ) ^ d * E - E - 1 + bcError d) -
      (k : ℝ) * ((2 : ℝ) ^ d * E - E - 1) = (k : ℝ) * bcError d := by ring
  rw [heq, abs_mul, abs_of_pos hb.1] at hp
  calc
    _ ≤ 2 * Real.pi * (|(k : ℝ)| * bcError d) := hp
    _ ≤ 2 * Real.pi * (|(k : ℝ)| * (1 / (2 : ℝ) ^ d)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb.2.le (abs_nonneg _)) (by positivity)
    _ = _ := by ring

theorem bc_inverse_pow_two_sum_le_two (N : ℕ) :
    (∑ d ∈ Icc 1 N, (1 : ℝ) / (2 : ℝ) ^ d) ≤ 2 := by
  calc
    _ ≤ ∑ d ∈ range (N + 1), (1 : ℝ) / (2 : ℝ) ^ d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr (by have h := (mem_Icc.mp hd).2; omega)
      · intro d _ _
        positivity
    _ = ∑ d ∈ range (N + 1), (1 / 2 : ℝ) ^ d := by simp only [one_div, inv_pow]
    _ ≤ 2 := sum_geometric_two_le (N + 1)

theorem bc_logMean_fourier_error_le (k : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    ‖logMean (bcFourierPhase k) N -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        logMean (ebFourierPhase k) N‖ ≤
      4 * Real.pi * |(k : ℝ)| / Real.log N := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have heq : logMean (bcFourierPhase k) N -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        logMean (ebFourierPhase k) N =
      (∑ d ∈ Icc 1 N, (bcFourierPhase k d -
        phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
          ebFourierPhase k d) / (d : ℂ)) / (Real.log N : ℂ) := by
    simp only [logMean, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ‖(bcFourierPhase k d -
        phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
          ebFourierPhase k d) / (d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N, ‖bcFourierPhase k d -
        phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
          ebFourierPhase k d‖ := by
      apply sum_le_sum
      intro d hd
      rw [norm_div, Complex.norm_natCast]
      apply div_le_self (norm_nonneg _)
      exact_mod_cast (mem_Icc.mp hd).1
    _ ≤ ∑ d ∈ Icc 1 N, 2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ d :=
      sum_le_sum (fun d hd => bcFourierPhase_error_le k (mem_Icc.mp hd).1)
    _ = (2 * Real.pi * |(k : ℝ)|) *
        (∑ d ∈ Icc 1 N, (1 : ℝ) / (2 : ℝ) ^ d) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ 4 * Real.pi * |(k : ℝ)| := by
      have hh := mul_le_mul_of_nonneg_left (bc_inverse_pow_two_sum_le_two N)
        (by positivity : 0 ≤ 2 * Real.pi * |(k : ℝ)|)
      nlinarith

theorem bc_logMean_fourier_error_tendsto_zero (k : ℤ) :
    Tendsto (fun N => logMean (bcFourierPhase k) N -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        logMean (ebFourierPhase k) N) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    4 * Real.pi * |(k : ℝ)| / Real.log N) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact bc_logMean_fourier_error_le k hN
  · simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      LambertDigits.Averages.tendsto_log_natCast_atTop.inv_tendsto_atTop.const_mul
        (4 * Real.pi * |(k : ℝ)|)

/-- The full rotated limit measure from the existing marked hit law. -/
theorem baileyCrandall_log_circle_limit_from_hit_law {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    Tendsto (sequenceLogCircleEmpirical baileyCrandall) atTop
      (𝓝 (rotatedCircleLaw (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (finiteCirclePush (tauCircleLaw π hπ)))) := by
  apply sequenceLogCircleEmpirical_tendsto_of_fourier
  intro k
  rw [circleFourier_rotatedCircleLaw, circleFourier_finiteCirclePush, tauCircleLaw_fourier]
  have hbase : Tendsto (fun N =>
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        logMean (ebFourierPhase k) N) atTop
      (𝓝 (phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        fourierLimitTau π k)) :=
    (erdosBorwein_two_fourier_log_limit hπ hT k).const_mul
      (phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))
  have h := (bc_logMean_fourier_error_tendsto_zero k).add hbase
  simp only [zero_add, sub_add_cancel] at h
  change Tendsto (logMean (bcFourierPhase k)) atTop
    (𝓝 (phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
      fourierLimitTau π k))
  exact h

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.baileyCrandall_log_circle_limit_from_hit_law
#print axioms LambertDigits.Certificates.baileyCrandall_log_circle_limit_from_hit_law
