import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.MeanAssembly
import LambertDigits.Digits.Foundation.BinaryObstruction.DigitBlocks
import Mathlib.Tactic.Linarith

/-!
# An explicit finite threshold for the carry error

This module removes the need for any asymptotic logarithm or square-root
estimate in the final nonnormality proof.  The deliberately generous
threshold is a proved sufficient threshold for a prefix-cost inequality;
it is not a numerical prediction about digit frequencies.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

theorem log_two_add_one_le_two_sqrt_add_two (N : ℕ) :
    Nat.log 2 N + 1 ≤ 2 * Nat.sqrt N + 2 := by
  have hp : Nat.sqrt N + 1 ≤ 2 ^ (Nat.sqrt N + 1) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hsq := Nat.pow_le_pow_left hp 2
  have hN : N < 2 ^ (2 * (Nat.sqrt N + 1)) := by
    calc
      N < (Nat.sqrt N + 1) ^ 2 := by simpa using Nat.lt_succ_sqrt' N
      _ ≤ (2 ^ (Nat.sqrt N + 1)) ^ 2 := hsq
      _ = 2 ^ (2 * (Nat.sqrt N + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hl := Nat.log_lt_of_lt_pow' (by omega : 2 * (Nat.sqrt N + 1) ≠ 0) hN
  omega

theorem mean_bound_with_carry_lt (N : ℕ) (hN : 9000000 ≤ N) :
    (54557 / 36864 : ℝ) * N + 20 * Nat.sqrt N + Nat.log 2 N + 1 <
      (149 / 100 : ℝ) * N := by
  have hsNat : 3000 ≤ Nat.sqrt N := Nat.le_sqrt'.2 (by norm_num; exact hN)
  have hs : (3000 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsNat
  have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hlog : (Nat.log 2 N : ℝ) + 1 ≤ 2 * Nat.sqrt N + 2 := by
    exact_mod_cast log_two_add_one_le_two_sqrt_add_two N
  have hmul : 0 ≤ (Nat.sqrt N : ℝ) * ((Nat.sqrt N : ℝ) - 3000) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs)
  have herror : 22 * (Nat.sqrt N : ℝ) + 2 ≤ (N : ℝ) / 100 := by
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  nlinarith [binary_cost_mean_coefficient_lt_thirty_seven_twenty_fifths]

end LambertDigits.Digits.Foundation.BinaryObstruction
