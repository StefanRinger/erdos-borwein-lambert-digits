import LambertDigits.Certificates.BasicData
import LambertDigits.Certificates.Q2MassComparison
import LambertDigits.Certificates.Q2Certificate

/-!
# The sharp Q₂ zero-digit interval

The concrete integer calculation, finite product-measure identification,
Poisson truncation remainder, and existing 120-column remainder are
combined here for the actual half-open cylinder mass.
-/

namespace LambertDigits.Certificates

noncomputable section

/-- The concrete kernel counter encloses the retained real mass. -/
theorem qTwo_retained_120_real_bounds :
    (5140071734829825 / 10 ^ 16 : ℝ) ≤
        (Real.exp (-1)) ^ 120 * finitePoissonZeroCoefficient 120 20 ∧
      (Real.exp (-1)) ^ 120 * finitePoissonZeroCoefficient 120 20 ≤
        (5140071734829827 / 10 ^ 16 : ℝ) := by
  have h := finitePoissonCoefficient_real_bounds_of_certificate
    120 20 q2Numerator120 (5140071734829825 / 10 ^ 16)
      (5140071734829827 / 10 ^ 16) finitePoissonIntegerZeroWeight_120_eq
      q2_retained_rational_lower q2_retained_rational_upper
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

/-- Theorem / Corollary: the actual Q₂ mass of `[0,1/2)`.
-/
theorem qTwo_zero_probability_interval :
    (5140071734829 / 10 ^ 13 : ℝ) ≤ pZeroQTwo ∧
      pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) := by
  have hfinite := qTwo_retained_120_real_bounds
  have hprefix := qTwo_prefix_twenty_coefficient_bounds 120
  have hcut := qTwo_poisson_cutoff_error_lt
  have hrest :
      |pZeroQTwo - LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne 120| <
        1 / (10 : ℝ) ^ 15 := by
    simpa only [pZeroQTwo] using LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_120_error_lt
  rcases abs_lt.mp hrest with ⟨hleft, hright⟩
  have hmarginL : (5140071734829 / 10 ^ 13 : ℝ) ≤
      5140071734829825 / 10 ^ 16 - 1 / 10 ^ 15 := by norm_num
  have hmarginU : (5140071734829827 / 10 ^ 16 : ℝ) +
      1 / 10 ^ 17 + 1 / 10 ^ 15 ≤ 5140071734830 / 10 ^ 13 := by norm_num
  constructor
  · linarith only [hfinite.1, hprefix.1, hleft, hmarginL]
  · linarith only [hfinite.2, hprefix.2, hright, hcut, hmarginU]

theorem qTwo_zero_probability_gt_half : (1 / 2 : ℝ) < pZeroQTwo := by
  have h := qTwo_zero_probability_interval.1
  have hhalf : (1 / 2 : ℝ) < 5140071734829 / 10 ^ 13 := by norm_num
  exact hhalf.trans_le h

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.finitePoissonCoefficient_exp_bounds
#print axioms LambertDigits.Certificates.finitePoissonCoefficient_exp_bounds
#check @LambertDigits.Certificates.qTwo_retained_120_real_bounds
#print axioms LambertDigits.Certificates.qTwo_retained_120_real_bounds
#check @LambertDigits.Certificates.qTwo_zero_probability_interval
#print axioms LambertDigits.Certificates.qTwo_zero_probability_interval
#check @LambertDigits.Certificates.qTwo_zero_probability_gt_half
#print axioms LambertDigits.Certificates.qTwo_zero_probability_gt_half
