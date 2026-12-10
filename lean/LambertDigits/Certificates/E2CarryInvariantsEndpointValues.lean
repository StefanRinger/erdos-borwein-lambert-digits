import LambertDigits.Certificates.ExpConstants

/-! Rational endpoint checks for the 28-step positive subinvariant certificate.
These are arithmetic facts; the finite kernel supplies their probabilistic meaning. -/

namespace LambertDigits.Certificates

def e2InvariantFactor : ℚ := 999999629 / 10 ^ 9
def e2InvariantEven28 : ℕ := 704485527513742992731595644646
def e2InvariantOdd28 : ℕ := 563152121364587578948473907702
def e2InvariantEven56 : ℕ := 704478209354736245079631686618
def e2InvariantOdd56 : ℕ := 563146271369650595793838408049

def e2InvariantEvenLower : ℚ := (e2InvariantEven56 : ℚ) / (2 : ℚ) ^ 100
def e2InvariantOddLower : ℚ := (e2InvariantOdd56 : ℚ) / (2 : ℚ) ^ 100

theorem e2InvariantEven56_le :
    e2InvariantEvenLower ≤ e2InvariantFactor ^ 28 *
      ((e2InvariantEven28 : ℚ) / (2 : ℚ) ^ 100) := by
  norm_num [e2InvariantEvenLower, e2InvariantEven56, e2InvariantFactor,
    e2InvariantEven28]

theorem e2InvariantOdd56_le :
    e2InvariantOddLower ≤ e2InvariantFactor ^ 28 *
      ((e2InvariantOdd28 : ℚ) / (2 : ℚ) ^ 100) := by
  norm_num [e2InvariantOddLower, e2InvariantOdd56, e2InvariantFactor,
    e2InvariantOdd28]

theorem e2InvariantEvenLower_half : (1 / 2 : ℚ) ≤ e2InvariantEvenLower := by
  norm_num [e2InvariantEvenLower, e2InvariantEven56]

theorem e2InvariantPrinted_lower :
    (50754291 : ℚ) / 10 ^ 8 + 16 / (10 : ℚ) ^ 9 ≤
      1 / 2 + expNegOneLower ^ 2 * (e2InvariantEvenLower - 1 / 2) := by
  norm_num [e2InvariantEvenLower, e2InvariantEven56, expNegOneLower]

theorem e2InvariantPrinted_upper :
    1 / 2 + expNegOneUpper ^ 2 * (1 / 2 - e2InvariantOddLower) +
      16 / (10 : ℚ) ^ 9 ≤ (50754579 : ℚ) / 10 ^ 8 := by
  norm_num [e2InvariantOddLower, e2InvariantOdd56, expNegOneUpper]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2InvariantEven56_le
#print axioms LambertDigits.Certificates.e2InvariantOdd56_le
#print axioms LambertDigits.Certificates.e2InvariantPrinted_lower
#print axioms LambertDigits.Certificates.e2InvariantPrinted_upper
