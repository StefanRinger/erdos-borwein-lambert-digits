import LambertDigits.Pisot.Rates.EffectiveModelAtMass
import LambertDigits.Pisot.Rates.EffectiveSourceBounds
import LambertDigits.Rates.Pisot.Arithmetic.RemainderTwentyFiveBudget
import LambertDigits.Rates.Effective.RemainderRate

/-! # The actual signed remainder at an explicit active mass -/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: one explicit mass for the genuine
two-sided remainder and its numerical rate.
-/
def signedRemainderMassThreshold (d : MStarDataDiv a) (padding : ℝ) : ℝ :=
  max (signedArithmeticMassThreshold d padding) (exp LambertDigits.Rates.Effective.remainderNuThreshold)

/-- The actual signed remainder satisfies the finite entropy bound
with the literal variance constant twenty-five. -/
theorem signed_remainder_twentyfive_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    0 ≤ multiplicativeMeanRemainderEntropy d padding Y ∧
    multiplicativeMeanRemainderEntropy d padding Y /
      (((dilations (multiplicativeD d padding Y)).card : ℝ)*multiplicativeEll d padding Y) ≤
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+25)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card : ℝ)/(D d Y : ℝ) := by
  have ha := signed_arithmetic_old_tests d padding Y hmass
  obtain ⟨hD, hDlog⟩ := LambertDigits.Rates.Effective.dilation_remainder_tests d 2 Y ha
  have hh := multiplicative_remainder_bits_twentyfive_at d padding Y
    (fun s => signed_model_of_mass d hpadding Y hmass s)
    (LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y ha)
    (LambertDigits.Rates.Effective.nu_ge_198 d 2 Y ha) hD hDlog
    (LambertDigits.Rates.Effective.repeated_boundary_le_one d 2 Y ha)
    (LambertDigits.Rates.Effective.two_modulus_le_sample d 2 Y ha)
    (LambertDigits.Rates.Effective.exceptional_primes_le_dilation d 2 Y ha)
    (signed_padding_le_word_of_mass d hpadding Y hmass)
    (fun s _ t ht n hn => signed_arithmetic_bounds_of_mass d hpadding Y hmass s t ht n hn)
  exact hh

/-- `thm:rate-pisot`: the genuine signed remainder has
the unchanged numerical entropy coefficient at every larger mass.
-/
theorem signed_remainder_rate_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedRemainderMassThreshold d padding ≤ lambda d Y) :
    0 ≤ multiplicativeMeanRemainderEntropy d padding Y ∧
    multiplicativeMeanRemainderEntropy d padding Y /
      (((dilations (multiplicativeD d padding Y)).card : ℝ)*multiplicativeEll d padding Y) ≤
      LambertDigits.Rates.Effective.explicitRemainderConstant * budgetWeight (nu d Y) := by
  have ha : signedArithmeticMassThreshold d padding ≤ lambda d Y :=
    (le_max_left _ _).trans hmass
  have hn : LambertDigits.Rates.Effective.remainderNuThreshold ≤ nu d Y := by
    have hh := log_le_log (exp_pos LambertDigits.Rates.Effective.remainderNuThreshold)
      ((le_max_right _ _).trans hmass)
    simpa only [log_exp, nu, activeNu] using hh
  obtain ⟨hzero, hbound⟩ := signed_remainder_twentyfive_of_mass d hpadding Y ha
  exact ⟨hzero, hbound.trans (LambertDigits.Rates.Effective.literal_remainder_budget_le_rate_at d Y hn)⟩

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.signed_remainder_twentyfive_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_remainder_rate_of_mass
