import LambertDigits.Digits.Foundation.BinaryObstruction.Series
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.FiniteThreshold

/-!
# Unconditional nonnormality of the actual Erdős–Borwein constants

The hypotheses of the principal theorems are only `3 ≤ t`.  In particular,
the coefficient bound, its finite mean estimate, summability, the Lambert
identity, and the carry estimate are all proved upstream, rather than
assumed at this final interface.

The conclusion is stronger than failure of full normality: simple normality
fails both in the defining base `2^t` and in binary.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.BinaryObstruction

lemma eight_le_pow_two {t : ℕ} (ht : 3 ≤ t) : 8 ≤ 2 ^ t := by
  calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht

/-- A fully explicit prefix-cost deficit, valid beyond a fixed finite threshold. -/
theorem coeffValue_prefix_cost_lt {t N : ℕ} (ht : 3 ≤ t) (hN : 9000000 ≤ N) :
    (bitSum (radixPrefix (2 ^ t) (coeffValue (2 ^ t)) N) : ℝ) / (N : ℝ) <
      149 / 100 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (div_lt_iff₀ hNpos).2
  have hcarry : (bitSum (radixPrefix (2 ^ t) (coeffValue (2 ^ t)) N) : ℝ) ≤
      (∑ n ∈ Ioc 0 N, (bitSum (tau n) : ℝ)) + Nat.log 2 N + 1 := by
    unfold radixPrefix
    exact_mod_cast bitSum_scaled_floor_le ht (show 1 ≤ N by omega)
  calc
    _ ≤ (∑ n ∈ Ioc 0 N, (bitSum (tau n) : ℝ)) + Nat.log 2 N + 1 := hcarry
    _ ≤ (54557 / 36864 : ℝ) * N + 20 * Nat.sqrt N + Nat.log 2 N + 1 := by
      linarith [sum_bitSum_tau_le N]
    _ < (149 / 100 : ℝ) * N := mean_bound_with_carry_lt N hN

theorem coeffValue_prefix_cost_eventually_le {t : ℕ} (ht : 3 ≤ t) :
    ∀ᶠ N : ℕ in atTop,
      (bitSum (radixPrefix (2 ^ t) (coeffValue (2 ^ t)) N) : ℝ) / (N : ℝ) ≤
        149 / 100 := by
  filter_upwards [eventually_ge_atTop 9000000] with N hN
  exact (coeffValue_prefix_cost_lt ht hN).le

theorem coeffValue_pow_two_not_simplyNormal {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsSimplyNormal (2 ^ t) (coeffValue (2 ^ t)) := by
  intro hnormal
  have hlim := hnormal.tendsto_bitSum_prefix (coeffValue_nonneg _)
    (coeffValue_lt_one (eight_le_pow_two ht))
  have hbound := le_of_tendsto hlim (coeffValue_prefix_cost_eventually_le ht)
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

theorem coeffValue_pow_two_not_simplyNormal_binary {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsSimplyNormal 2 (coeffValue (2 ^ t)) := by
  intro hnormal
  have hlim := hnormal.tendsto_bitSum_prefix_of_binary (t := t)
    (by omega) (coeffValue_nonneg _)
    (coeffValue_lt_one (eight_le_pow_two ht))
  have hbound := le_of_tendsto hlim (coeffValue_prefix_cost_eventually_le ht)
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

/-- End-to-end non-simple-normality of `∑' n: ℕ+, 1 / ((2^t)^n - 1)`.
-/
theorem erdosBorwein_pow_two_not_simplyNormal {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsSimplyNormal (2 ^ t) (erdosBorwein (2 ^ t)) := by
  rw [← coeffValue_eq_erdosBorwein (show 2 ≤ 2 ^ t by have := eight_le_pow_two ht; omega)]
  exact coeffValue_pow_two_not_simplyNormal ht

theorem erdosBorwein_pow_two_not_simplyNormal_binary {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsSimplyNormal 2 (erdosBorwein (2 ^ t)) := by
  rw [← coeffValue_eq_erdosBorwein (show 2 ≤ 2 ^ t by have := eight_le_pow_two ht; omega)]
  exact coeffValue_pow_two_not_simplyNormal_binary ht

theorem erdosBorwein_pow_two_not_normal {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsNormal (2 ^ t) (erdosBorwein (2 ^ t)) :=
  fun h => erdosBorwein_pow_two_not_simplyNormal ht h.isSimplyNormal

theorem erdosBorwein_pow_two_not_normal_binary {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsNormal 2 (erdosBorwein (2 ^ t)) :=
  fun h => erdosBorwein_pow_two_not_simplyNormal_binary ht h.isSimplyNormal

theorem erdosBorwein_eight_not_simplyNormal :
    ¬ IsSimplyNormal 8 (erdosBorwein 8) := by
  simpa using erdosBorwein_pow_two_not_simplyNormal (t := 3) (by decide)

theorem erdosBorwein_eight_not_normal :
    ¬ IsNormal 8 (erdosBorwein 8) := by
  simpa using erdosBorwein_pow_two_not_normal (t := 3) (by decide)

theorem erdosBorwein_eight_not_simplyNormal_binary :
    ¬ IsSimplyNormal 2 (erdosBorwein 8) := by
  simpa using erdosBorwein_pow_two_not_simplyNormal_binary (t := 3) (by decide)

theorem erdosBorwein_eight_not_normal_binary :
    ¬ IsNormal 2 (erdosBorwein 8) := by
  simpa using erdosBorwein_pow_two_not_normal_binary (t := 3) (by decide)

end LambertDigits.Digits.Foundation.BinaryObstruction
