import LambertDigits.Certificates.E2FineConnection
import LambertDigits.Certificates.E2FineEndpointValues
import LambertDigits.Certificates.E2CertificateFine
import LambertDigits.Certificates.E2FineMarksConnection

/-!
# The printed E(2) interval from the refined kernel calculation

The numbers come from complete integer certificates. The marks are
connected to the actual law through the established CRT lower weight
and limit passage. The remainder budget for the infinite carry is
16 / 10^9, including the exact leading-column parity factor.
-/

open MeasureTheory

namespace LambertDigits.Certificates

noncomputable section

theorem e2FineColumnGrid_le_actual_column_mass (u : Fin 512) :
    (e2GridWeight e2FineGridScale 511 e2FineColumnGrid u : ℝ) ≤
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real {u.val} := by
  have h : (e2GridWeight e2FineGridScale 511 e2FineColumnGrid u : ℝ) ≤
      (e2FinitePoissonCoefficient 511 14 expNegOneLower
        (e2GridWeight e2FineGridScale 511 e2FineMarkGrid) u.val : ℝ) :=
    Rat.cast_mono (K := ℝ) (e2FineColumnGrid_lower u)
  exact h.trans (e2FinitePoissonCoefficient_le_mass
    (LambertDigits.Digits.Laws.integerMarkLaw LambertDigits.Digits.Laws.elementaryMarkDensity
      LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 511 14 u.val
    expNegOneLower (e2GridWeight e2FineGridScale 511 e2FineMarkGrid)
    (e2GridWeight_nonneg _ _ _) e2FineMarkGrid_le_actual_mass expNegOneLower_le)

/-- The exact interval from Theorem for the actual half-open zero-cylinder mass.
-/
theorem erdosBorwein_zero_probability_interval :
    (50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
      pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) := by
  have h := erdosBorwein_interval_of_column_certificate 511
    (e2GridWeight e2FineGridScale 511 e2FineColumnGrid)
    (e2GridWeight_nonneg _ _ _) e2FineColumnGrid_le_actual_column_mass
    e2FineCarryEvenLower e2FineCarryOddLower
    ((50754291 : ℚ) / 10 ^ 8) ((50754579 : ℚ) / 10 ^ 8)
    e2FineCarryEvenLower_half e2FineCarryEven_lower e2FineCarryOdd_lower
    (by simpa only [expNegTwoLower] using e2FinePrinted_lower)
    (by simpa only [expNegTwoUpper] using e2FinePrinted_upper)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.e2FineColumnGrid_le_actual_column_mass
#print axioms LambertDigits.Certificates.e2FineColumnGrid_le_actual_column_mass
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_interval
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_interval
