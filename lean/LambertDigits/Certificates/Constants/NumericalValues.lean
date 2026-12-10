import LambertDigits.Certificates.Constants.NumericsRemainder
import LambertDigits.Certificates.Constants.NumericsConstants

/-! Checked remainder endpoints for the actual zero-digit models.
The two sharp paper intervals are outside the scope of this file. -/

namespace LambertDigits.Certificates.Constants

theorem qTwo_zero_probability_prefix_120_error_lt :
    |LambertDigits.Digits.Laws.unmarkedCircleLaw.real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne 120| <
      1 / (10 : ℝ) ^ 15 :=
  (qTwo_zero_probability_prefix_error 120 64 (by decide)).trans_lt
    qTwo_remainder_120_64_lt

theorem erdosBorwein_zero_probability_prefix_120_error_lt :
    |(LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
        (Set.Ico (0 : ℝ) (1 / 2)) -
      binaryPrefixZeroProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 120| <
      1 / (10 : ℝ) ^ 15 :=
  (erdosBorwein_zero_probability_prefix_error 120 64 (by decide)).trans_lt
    erdosBorwein_remainder_120_64_lt

end LambertDigits.Certificates.Constants

#check @LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae
#print axioms LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae

#check @LambertDigits.Certificates.Constants.binaryRandomTail_probability_le
#print axioms LambertDigits.Certificates.Constants.binaryRandomTail_probability_le

#check @LambertDigits.Certificates.Constants.binary_zero_change_small_tail
#print axioms LambertDigits.Certificates.Constants.binary_zero_change_small_tail

#check @LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error_two_cylinders
#print axioms LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error_two_cylinders

#check @LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error

#check @LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_error

#check @LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_error

#check @LambertDigits.Certificates.Constants.binaryParityUpper_le_four_sevenths
#print axioms LambertDigits.Certificates.Constants.binaryParityUpper_le_four_sevenths

#check @LambertDigits.Certificates.Constants.qTwo_remainder_120_64_lt
#print axioms LambertDigits.Certificates.Constants.qTwo_remainder_120_64_lt

#check @LambertDigits.Certificates.Constants.erdosBorwein_remainder_120_64_lt
#print axioms LambertDigits.Certificates.Constants.erdosBorwein_remainder_120_64_lt

#check @LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_120_error_lt
#print axioms LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_120_error_lt

#check @LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_120_error_lt
#print axioms LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_120_error_lt
