import LambertDigits.Digits.Foundation.BinaryObstruction.Bits
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Binary costs of complete blocks and bounded carries -/

open Finset

namespace LambertDigits.Digits.Foundation.BinaryObstruction

theorem bitSum_le_length (n : ℕ) : bitSum n ≤ (Nat.digits 2 n).length := by
  have hh := List.sum_le_card_nsmul (Nat.digits 2 n) 1
    (fun a ha => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) ha))
  simpa [bitSum] using hh

theorem bitSum_le_log (n : ℕ) : bitSum n ≤ Nat.log 2 n + 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simpa [Nat.length_digits 2 n (by decide) hn] using bitSum_le_length n

theorem bitSum_le_log_of_le {n N : ℕ} (hn : n ≤ N) :
    bitSum n ≤ Nat.log 2 N + 1 :=
  (bitSum_le_log n).trans (Nat.add_le_add_right (Nat.log_mono_right hn) 1)

theorem bitSum_append (k m n : ℕ) (hm : m < 2 ^ k) :
    bitSum (m + 2 ^ k * n) = bitSum m + bitSum n := by
  have hsplit := bitSum_mod_add_div k (m + 2 ^ k * n)
  have hp : 0 < 2 ^ k := pow_pos (by decide) k
  have hmod : (m + 2 ^ k * n) % 2 ^ k = m := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hm]
  have hdiv : (m + 2 ^ k * n) / 2 ^ k = n := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hm, zero_add]
  rw [hmod, hdiv] at hsplit
  exact hsplit.symm

theorem bitSum_mod_le (k n : ℕ) : bitSum (n % 2 ^ k) ≤ bitSum n := by
  have hh := bitSum_mod_add_div k n
  omega

/-- Every binary place is one in exactly half of the complete set of words. -/
theorem two_mul_sum_bitSum_range_pow_two (t : ℕ) :
    2 * (∑ n ∈ Finset.range (2 ^ t), bitSum n) = t * 2 ^ t := by
  have hh := Nat.sum_sum_digits_eq (b := 2) (by decide) t
  change (∑ n ∈ Finset.range (2 ^ t), bitSum n) = _ at hh
  cases t with
  | zero => simp
  | succ t =>
      simp only [Nat.add_sub_cancel, Nat.choose_self, mul_one] at hh
      rw [hh, pow_succ]
      ring

end LambertDigits.Digits.Foundation.BinaryObstruction
