import LambertDigits.NumberFields.Quadratic.Definitions
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients

/-! # The literal odd divisor-count coefficients belong to M-star

The existing coprimality filter at the sole exceptional prime two is exactly
the odd-index restriction used in the negative-sign V-series.  The other
main coefficient is already covered by `LambertDigits.Pisot.Transfer.oddDivisorSum_isMStar`.
-/

noncomputable section

namespace LambertDigits.NumberFields.Quadratic

theorem oddTau_eq_coprimeTauCoefficients :
    oddTau = LambertDigits.Resonance.ZeroBlocks.coprimeTauCoefficients 2 := by
  funext n
  simp only [oddTau, LambertDigits.Resonance.ZeroBlocks.coprimeTauCoefficients,
    Nat.coprime_two_right, LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]

theorem oddTau_isMStar : LambertDigits.Resonance.ZeroBlocks.IsMStar 2 oddTau := by
  rw [oddTau_eq_coprimeTauCoefficients]
  exact LambertDigits.Resonance.ZeroBlocks.coprimeTauCoefficients_isMStar (by decide : 0 < 2)

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.oddTau_eq_coprimeTauCoefficients
#print axioms LambertDigits.NumberFields.Quadratic.oddTau_isMStar
