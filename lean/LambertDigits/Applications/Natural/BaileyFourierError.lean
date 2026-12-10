import LambertDigits.Certificates.BaileyCrandallPerturbation
import LambertDigits.Digits.Laws.ScalesNormality

/-! The exact natural-average error for all Bailey--Crandall Fourier frequencies. -/

noncomputable section
open Filter Finset
open LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Topology

namespace LambertDigits.Applications.Natural

/-- Paper: cor:bailey-crandall (Corollary 3.18), quantitative ordinary-prefix Fourier error.
-/
theorem baileyFourierMeanErrorBound (k : ℤ) {X : ℝ} (hX : 0 < X) :
    ‖cesaroMeanReal (bcFourierPhase k) X -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        cesaroMeanReal (ebFourierPhase k) X‖ ≤
      4 * Real.pi * |(k : ℝ)| / X := by
  have heq : cesaroMeanReal (bcFourierPhase k) X -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        cesaroMeanReal (ebFourierPhase k) X =
      (∑ d ∈ Icc 1 ⌊X⌋₊, (bcFourierPhase k d -
        phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
          ebFourierPhase k d)) / (X : ℂ) := by
    simp only [cesaroMeanReal, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊X⌋₊, ‖bcFourierPhase k d -
        phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
          ebFourierPhase k d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊X⌋₊, 2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ d :=
      sum_le_sum (fun d hd => bcFourierPhase_error_le k (mem_Icc.mp hd).1)
    _ = (2 * Real.pi * |(k : ℝ)|) *
        (∑ d ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) / (2 : ℝ) ^ d) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ 4 * Real.pi * |(k : ℝ)| := by
      have hh := mul_le_mul_of_nonneg_left (bc_inverse_pow_two_sum_le_two ⌊X⌋₊)
        (by positivity : 0 ≤ 2 * Real.pi * |(k : ℝ)|)
      nlinarith

/-- Paper: cor:bailey-crandall (Corollary 3.18), the error tends to zero through every real prefix.
-/
theorem baileyFourierMeanErrorTendsto (k : ℤ) :
    Tendsto (fun X => cesaroMeanReal (bcFourierPhase k) X -
      phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        cesaroMeanReal (ebFourierPhase k) X) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun X : ℝ =>
    4 * Real.pi * |(k : ℝ)| / X) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact baileyFourierMeanErrorBound k hX
  · simpa only [div_eq_mul_inv, Pi.inv_apply, id_eq, mul_zero] using
      tendsto_id.inv_tendsto_atTop.const_mul (4 * Real.pi * |(k : ℝ)|)

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.baileyFourierMeanErrorBound
#print axioms LambertDigits.Applications.Natural.baileyFourierMeanErrorTendsto
