import LambertDigits.Pisot.Rates.EffectiveScales

/-! # Finite source and modulus bounds for the actual signed window -/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: the explicit mass leaves the required
four-modulus margin in the actual arithmetic sample.
-/
theorem four_modulus_le_sample_of_mass (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    4*Q d Y ≤ N d Y := by
  have ha := signed_arithmetic_old_tests d padding Y hmass
  have hl := LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y ha
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hl
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYN : (Y : ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  have hN0 : (0 : ℝ) < N d Y := hY0.trans_le hYN
  have hlogN := (LambertDigits.Rates.Effective.fourth_power_le_log_scale d Y hl).trans
    (log_le_log hY0 hYN)
  have hlogQ := LambertDigits.Rates.Effective.log_modulus_le_two_mass_sq d 2 Y ha
  have hpoly : 4+2*(lambda d Y)^2 ≤ 92*(lambda d Y)^4 := by
    have hs : 4 ≤ 92*(lambda d Y)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
    nlinarith only [hh, hl]
  have hlog : log (4*(Q d Y : ℝ)) ≤ log (N d Y : ℝ) := by
    rw [log_mul (by norm_num) (by exact_mod_cast (Q_pos d Y).ne')]
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
  have he := exp_le_exp.mpr hlog
  rw [exp_log (mul_pos (by norm_num) (by exact_mod_cast Q_pos d Y)), exp_log hN0] at he
  exact_mod_cast he

/-- `thm:rate-pisot`: every integer argument of the actual
signed source stays positive and below three times the sample length.
-/
theorem signed_arithmetic_bounds_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y)
    (s : ℕ) (t : ℤ) (ht : t ∈ multiplicativeShifts d padding Y)
    (n : ℕ) (hn : n ∈ apClass (multiplicativeN d padding Y)
      (frameworkModulus (multiplicativeD d padding Y)) s) :
    2 ≤ (n : ℤ)+t ∧ LambertDigits.Pisot.Transfer.signedArithmeticValue n t ≤ 3*multiplicativeN d padding Y := by
  have hlen := signed_cut_lengths_of_mass d hpadding Y hmass
  have hD : 1 ≤ multiplicativeD d padding Y := D_pos d Y
  have hnrange := mem_Ioc.mp (mem_filter.mp hn).1
  have hleft : (multiplicativeH d padding Y+1)*multiplicativeD d padding Y+1
      ≤ multiplicativeN d padding Y := by
    have hh : multiplicativeH d padding Y+2 ≤ Y := by omega
    have hm := Nat.mul_le_mul_left (multiplicativeD d padding Y) hh
    change (multiplicativeH d padding Y+1)*multiplicativeD d padding Y+1
      ≤ multiplicativeD d padding Y*Y
    nlinarith
  have hright : multiplicativeD d padding Y*
      (multiplicativeEll d padding Y+multiplicativeH d padding Y+1)
      ≤ multiplicativeN d padding Y :=
    Nat.mul_le_mul_left _ (by omega)
  have htlo := (mem_Icc.mp ht).1
  have hthi := (mem_Icc.mp ht).2
  change -((((multiplicativeH d padding Y+1)*multiplicativeD d padding Y : ℕ) : ℤ)) ≤ t at htlo
  change t ≤ (((multiplicativeD d padding Y*
    (multiplicativeEll d padding Y+multiplicativeH d padding Y+1) : ℕ) : ℤ)) at hthi
  have hnlo : (multiplicativeN d padding Y : ℤ) < n := by exact_mod_cast hnrange.1
  have hnhi : (n : ℤ) ≤ 2*multiplicativeN d padding Y := by exact_mod_cast hnrange.2
  have hleftZ : (((multiplicativeH d padding Y+1)*multiplicativeD d padding Y : ℕ) : ℤ)+1
      ≤ multiplicativeN d padding Y := by exact_mod_cast hleft
  have hrightZ : (((multiplicativeD d padding Y*
      (multiplicativeEll d padding Y+multiplicativeH d padding Y+1) : ℕ) : ℤ))
      ≤ multiplicativeN d padding Y := by exact_mod_cast hright
  have htwo : 2 ≤ (n : ℤ)+t := by omega
  refine ⟨htwo, ?_⟩
  have hupper : (n : ℤ)+t ≤ 3*multiplicativeN d padding Y := by omega
  have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast (show 0 ≤ (n : ℤ)+t by omega)
  omega

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.four_modulus_le_sample_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_arithmetic_bounds_of_mass
