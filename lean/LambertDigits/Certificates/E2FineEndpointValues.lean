import LambertDigits.Certificates.E2CarryInvariantsEndpointValues

/-!
# Final rational comparisons for the refined E(2) certificate

The constants are fixed natural-number or rational definitions. Only
their arithmetic ordering is checked here. Their identification as
lower weights in the actual carry calculation is supplied separately
by the integer certificate.
-/

namespace LambertDigits.Certificates

def e2FineEvenNumerator : ℕ := e2InvariantEven56
def e2FineOddNumerator : ℕ := e2InvariantOdd56

def e2FineCarryEvenLower : ℚ := e2InvariantEvenLower
def e2FineCarryOddLower : ℚ := e2InvariantOddLower

theorem e2FineCarryEvenLower_half : (1 / 2 : ℚ) ≤ e2FineCarryEvenLower :=
  e2InvariantEvenLower_half

theorem e2FinePrinted_lower :
    (50754291 : ℚ) / 10 ^ 8 + 16 / (10 : ℚ) ^ 9 ≤
      1 / 2 + expNegOneLower ^ 2 * (e2FineCarryEvenLower - 1 / 2) :=
  e2InvariantPrinted_lower

theorem e2FinePrinted_upper :
    1 / 2 + expNegOneUpper ^ 2 * (1 / 2 - e2FineCarryOddLower) +
      16 / (10 : ℚ) ^ 9 ≤ (50754579 : ℚ) / 10 ^ 8 :=
  e2InvariantPrinted_upper

end LambertDigits.Certificates

#check @LambertDigits.Certificates.e2FinePrinted_lower
#print axioms LambertDigits.Certificates.e2FinePrinted_lower
#check @LambertDigits.Certificates.e2FinePrinted_upper
#print axioms LambertDigits.Certificates.e2FinePrinted_upper
