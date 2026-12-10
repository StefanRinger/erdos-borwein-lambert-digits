import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTableCRT
import LambertDigits.Arithmetic.Model.DivisorDensityBasis.MultiplicationTableBounds

/-!
# Vanishing density of integers with an octave divisor

The proof combines exact finite Chinese-remainder means with two Rankin
inequalities. The threshold uses the reciprocal-prime mass, and Mertens-II
then absorbs the log-log factor required by the entropy argument.
-/

open Finset Filter Real
open scoped Topology
open PrimeGapNormality.Prime

namespace LambertDigits.Averages

namespace Ordinary

noncomputable section

/-- The exact octave density is bounded by the explicit decaying majorant. -/
theorem octaveDensity_le_rankinDensityMajorant {D : ℕ} (hD : 2 ≤ D) :
    octaveDensity D ≤ rankinDensityMajorant D := by
  let S : ℝ := mertensPrimeReciprocalSum D
  have hS : 0 ≤ S := rankin_prime_mass_nonneg D
  have hlogD : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < D))
  have hC := omegaMeanConstant_pos
  have hupper : exp (-((3 / 2 : ℝ) * S) * log (3 / 2)) * upperRankinProduct D ≤
      exp (3 * reciprocalSquareBudget) * exp (-S / 16) := by
    calc
      exp (-((3 / 2 : ℝ) * S) * log (3 / 2)) * upperRankinProduct D ≤
          exp (-((3 / 2 : ℝ) * S) * log (3 / 2)) *
            exp (S / 2 + 3 * reciprocalSquareBudget) :=
        mul_le_mul_of_nonneg_left (upperRankinProduct_le_exp D) (exp_pos _).le
      _ ≤ exp (3 * reciprocalSquareBudget) * exp (-S / 16) := by
        rw [← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right two_fifths_le_log_three_halves hS
        nlinarith
  have hlower :
      exp (-((3 / 2 : ℝ) * S) * log (3 / 4)) *
          (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) * lowerRankinProduct D ≤
        2 * omegaMeanConstant * exp (15 * S / 16) / log D := by
    have hlog : log (3 / 4 : ℝ) = -log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, log_inv]
    have hexp :
        exp (-((3 / 2 : ℝ) * S) * log (3 / 4) + (3 / 4 : ℝ) * S - S / 4) ≤
          exp (15 * S / 16) := by
      apply exp_le_exp.mpr
      rw [hlog]
      have hm := mul_le_mul_of_nonneg_right log_four_thirds_le_seven_twentyfourths hS
      nlinarith
    calc
      exp (-((3 / 2 : ℝ) * S) * log (3 / 4)) *
            (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) * lowerRankinProduct D ≤
          exp (-((3 / 2 : ℝ) * S) * log (3 / 4)) *
            (2 * omegaMeanConstant * exp ((3 / 4 : ℝ) * S) / log D) *
              lowerRankinProduct D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_octave_omegaWeight_div_le_exp hD) (exp_pos _).le)
          (lowerRankinProduct_pos D).le
      _ ≤ exp (-((3 / 2 : ℝ) * S) * log (3 / 4)) *
            (2 * omegaMeanConstant * exp ((3 / 4 : ℝ) * S) / log D) * exp (-S / 4) :=
        mul_le_mul_of_nonneg_left (lowerRankinProduct_le_exp D) (by positivity)
      _ = (2 * omegaMeanConstant / log D) *
          exp (-((3 / 2 : ℝ) * S) * log (3 / 4) + (3 / 4 : ℝ) * S - S / 4) := by
        rw [show -S / 4 = -(S / 4) by ring, exp_sub, exp_add, exp_neg]
        ring
      _ ≤ (2 * omegaMeanConstant / log D) * exp (15 * S / 16) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  exact (octaveDensity_le_rankin D ((3 / 2 : ℝ) * S)).trans (add_le_add hupper hlower)

end

end Ordinary

/-- The density of integers with a divisor in the upper half of the cutoff
vanishes even after multiplication by log log of the cutoff. -/
theorem tendsto_octaveDensity_mul_loglog :
    Tendsto (fun D : ℕ => octaveDensity D * Real.log (Real.log D)) atTop (𝓝 0) := by
  have hL : Tendsto (fun D : ℕ => log (log D)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' _ _ Ordinary.tendsto_rankinDensityMajorant_mul_loglog
  · filter_upwards [hL.eventually_ge_atTop 0] with D hD
    exact mul_nonneg (octaveDensity_nonneg D) hD
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hL.eventually_ge_atTop 0] with D hD hL0
    exact mul_le_mul_of_nonneg_right (Ordinary.octaveDensity_le_rankinDensityMajorant hD) hL0

end LambertDigits.Averages
