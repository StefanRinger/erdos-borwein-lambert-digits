import LambertDigits.Primes.SiegelWalfisz.CharacterKernel
import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLRemainder

/-! # Existing adapters to the public character kernel

Finite character sums now reside in the character kernel. The following
mean, partial-sum and remainder adapters are mathematically unchanged.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.SiegelWalfisz

/-- Mean zero, as a separate adapter for the existing Mellin continuation. -/
theorem char_mean_eq_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : LambertDigits.PrimeInputs.charMean χ = 0 := by
  simp only [LambertDigits.PrimeInputs.charMean, LambertDigits.PrimeInputs.periodsMean,
    char_shift_sum_range_eq_zero χ hχ, zero_div]

theorem norm_charPartialSum_le_q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) :
    ‖LambertDigits.PrimeInputs.charPartialSum χ x‖ ≤ (q : ℝ) := by
  rw [LambertDigits.PrimeInputs.charPartialSum_eq_range]
  exact norm_char_shift_sum_le_q χ hχ ⌊x⌋₊

theorem norm_char_sums_remainder_le_q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) :
    ‖LambertDigits.PrimeInputs.charSumsRemainder χ x‖ ≤ (q : ℝ) := by
  by_cases hx : 1 < x
  · simpa only [LambertDigits.PrimeInputs.charSumsRemainder, if_pos hx, char_mean_eq_zero χ hχ,
      mul_zero, sub_zero] using norm_charPartialSum_le_q χ hχ x
  · simp only [LambertDigits.PrimeInputs.charSumsRemainder, if_neg hx, norm_zero]
    exact Nat.cast_nonneg q

#print axioms character_partial_sum
#print axioms char_mean_eq_zero
#print axioms norm_char_sums_remainder_le_q

end LambertDigits.Primes.SiegelWalfisz
