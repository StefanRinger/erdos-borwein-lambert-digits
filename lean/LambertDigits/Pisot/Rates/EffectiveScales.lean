import LambertDigits.Rates.Effective.ArithmeticTests
import LambertDigits.Rates.Pisot.Arithmetic.ScaleBounds

/-! # Explicit active-mass bounds for the signed Pisot window

The unchanged arithmetic thresholds are used with the harmless base
two parameter. Only the actual two-sided padding needs a new bound.
-/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- `thm:rate-pisot`: one literal active-mass threshold for
the signed arithmetic source and its finite remainder tests.
-/
def signedArithmeticMassThreshold (d : MStarDataDiv a) (padding : ℝ) : ℝ :=
  max (LambertDigits.Rates.Effective.arithmeticMassThreshold d 2) (8*padding+32)

/-- The arithmetic mass tests follow from the scalar bounds. -/
theorem signed_arithmetic_old_tests (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    LambertDigits.Rates.Effective.arithmeticMassThreshold d 2 ≤ lambda d Y :=
  (le_max_left _ _).trans hmass

/-- The actual two-sided reading length is bounded at the explicit mass. -/
theorem signed_reading_length_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    ((multiplicativeEll d padding Y + 2*multiplicativeH d padding Y+2 : ℕ) : ℝ)
      ≤ 2*(lambda d Y)^2 := by
  have hl := d.activeScale_ge_two (Y : ℝ)
  change 2 ≤ lambda d Y at hl
  have ht : 8*padding+32 ≤ lambda d Y := (le_max_right _ _).trans hmass
  have hH : (multiplicativeH d padding Y : ℝ) < padding*lambda d Y+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hpadding (by linarith))
  have hell : (multiplicativeEll d padding Y : ℝ) ≤ (lambda d Y)^2 :=
    Nat.floor_le (sq_nonneg _)
  have hp := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ lambda d Y by linarith)
  push_cast
  nlinarith

/-- The signed padding is short enough for the finite remainder theorem. -/
theorem signed_padding_le_word_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    2*multiplicativeH d padding Y+3 ≤ multiplicativeEll d padding Y := by
  have hl := d.activeScale_ge_two (Y : ℝ)
  change 2 ≤ lambda d Y at hl
  have ht : 8*padding+32 ≤ lambda d Y := (le_max_right _ _).trans hmass
  have hH : (multiplicativeH d padding Y : ℝ) < padding*lambda d Y+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hpadding (by linarith))
  have hell : (lambda d Y)^2 < (multiplicativeEll d padding Y : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hp := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ lambda d Y by linarith)
  have hh : (2 : ℝ)*multiplicativeH d padding Y+3 ≤ multiplicativeEll d padding Y := by
    nlinarith
  exact_mod_cast hh

/-- The whole signed window has at most the model's permitted cube mass. -/
theorem signed_window_card_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    ((multiplicativeShifts d padding Y).card : ℝ) ≤ (lambda d Y)^3 := by
  have hlen := signed_reading_length_of_mass d hpadding Y hmass
  have hD := LambertDigits.Rates.Effective.dilation_le_quarter_mass d 2 Y
    (signed_arithmetic_old_tests d padding Y hmass)
  have hl := d.activeScale_ge_two (Y : ℝ)
  change 2 ≤ lambda d Y at hl
  have hm := mul_le_mul hD hlen (by positivity)
    (show 0 ≤ lambda d Y/4 by linarith)
  rw [multiplicative_shifts_card]
  push_cast at hm ⊢
  nlinarith [sq_nonneg (lambda d Y-2)]

/-- Every pair of actual signed shifts satisfies the strict model diameter bound. -/
theorem signed_window_diameter_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y)
    {t u : ℤ} (ht : t ∈ multiplicativeShifts d padding Y)
    (hu : u ∈ multiplicativeShifts d padding Y) :
    |(t : ℝ)-u| < (lambda d Y)^12 := by
  have hd := multiplicative_shifts_diameter d padding Y ht hu
  have hc := signed_window_card_of_mass d hpadding Y hmass
  have hdc : |(t : ℝ)-u| ≤ ((multiplicativeShifts d padding Y).card : ℝ) := by
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact (hdc.trans hc).trans_lt (pow_lt_pow_right₀
    (lt_of_lt_of_le (by norm_num : (1 : ℝ)<2) (d.activeScale_ge_two (Y : ℝ)))
    (by decide : (3 : ℕ)<12))

/-- Every cut length fits inside the original source scale at the explicit mass. -/
theorem signed_cut_lengths_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    multiplicativeEll d padding Y+multiplicativeH d padding Y+2 ≤ Y := by
  have hlen := signed_reading_length_of_mass d hpadding Y hmass
  have hmass0 := LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y
    (signed_arithmetic_old_tests d padding Y hmass)
  have hlY := LambertDigits.Rates.Effective.fourth_power_le_log_scale d Y hmass0
  have hself := log_le_self (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
  have hpoly : 2*(lambda d Y)^2 ≤ 92*(lambda d Y)^4 := by
    have hs : 2 ≤ 92*(lambda d Y)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
    nlinarith only [hh]
  have hb : ((multiplicativeEll d padding Y+multiplicativeH d padding Y+2 : ℕ) : ℝ)
      ≤ ((multiplicativeEll d padding Y+2*multiplicativeH d padding Y+2 : ℕ) : ℝ) := by
    exact_mod_cast (show multiplicativeEll d padding Y+multiplicativeH d padding Y+2 ≤
      multiplicativeEll d padding Y+2*multiplicativeH d padding Y+2 by omega)
  exact_mod_cast hb.trans (hlen.trans (hpoly.trans (hlY.trans hself)))

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.signed_arithmetic_old_tests
#print axioms LambertDigits.Pisot.Rates.signed_reading_length_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_padding_le_word_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_window_card_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_window_diameter_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_cut_lengths_of_mass
