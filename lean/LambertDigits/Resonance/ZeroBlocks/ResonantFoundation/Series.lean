import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact prefix, tail and integer-carry removal for coefficient series

All series hypotheses are explicit summability statements. The prefix includes
index zero, so no arbitrary convention for the arithmetic function at zero is
needed. Its contribution is an integer and disappears from the fractional part.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

def seriesValue (g : ℕ → ℕ) (B : ℕ) : ℝ :=
  ∑' n : ℕ, (g n : ℝ) / (B : ℝ) ^ n

def seriesPrefix (g : ℕ → ℕ) (B N : ℕ) : ℕ :=
  ∑ n ∈ range (N + 1), g n * B ^ (N - n)

def seriesTail (g : ℕ → ℕ) (B N : ℕ) : ℝ :=
  ∑' j : ℕ, (g (N + j + 1) : ℝ) / (B : ℝ) ^ (j + 1)

private lemma base_cast_ne_zero {B : ℕ} (hB : 2 ≤ B) : (B : ℝ) ≠ 0 := by
  exact_mod_cast (by omega : B ≠ 0)

private lemma scale_div_pow_le {b : ℝ} (hb : b ≠ 0) (N n : ℕ)
    (hn : n ≤ N) (x : ℝ) : b ^ N * (x / b ^ n) = x * b ^ (N - n) := by
  have hpow : b ^ N = b ^ (N - n) * b ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

private lemma scale_div_pow_add {b : ℝ} (hb : b ≠ 0) (N j : ℕ) (x : ℝ) :
    b ^ N * (x / b ^ (N + j)) = x / b ^ j := by
  rw [pow_add]
  field_simp

theorem summable_seriesTail_terms {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    Summable (fun j : ℕ => (g (N + j + 1) : ℝ) / (B : ℝ) ^ (j + 1)) := by
  have ht := (summable_nat_add_iff (N + 1)).mpr hs
  apply (ht.mul_left ((B : ℝ) ^ N)).congr
  intro j
  rw [show j + (N + 1) = N + (j + 1) by omega]
  simpa only [Nat.add_assoc] using
    scale_div_pow_add (base_cast_ne_zero hB) N (j + 1) (g (N + (j + 1)) : ℝ)

theorem scaled_seriesValue_eq_prefix_add_tail {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    (B : ℝ) ^ N * seriesValue g B = (seriesPrefix g B N : ℝ) + seriesTail g B N := by
  have hsum : seriesValue g B =
      (∑ n ∈ range (N + 1), (g n : ℝ) / (B : ℝ) ^ n) +
        ∑' j : ℕ, (g (j + (N + 1)) : ℝ) / (B : ℝ) ^ (j + (N + 1)) :=
    (hs.sum_add_tsum_nat_add (N + 1)).symm
  rw [hsum, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    simp only [seriesPrefix, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    apply sum_congr rfl
    intro n hn
    exact scale_div_pow_le (base_cast_ne_zero hB) N n
      (by have hh := mem_range.mp hn; omega) _
  · rw [← tsum_mul_left]
    unfold seriesTail
    apply tsum_congr
    intro j
    rw [show j + (N + 1) = N + (j + 1) by omega]
    simpa only [Nat.add_assoc] using
      scale_div_pow_add (base_cast_ne_zero hB) N (j + 1) (g (N + (j + 1)) : ℝ)

theorem fract_scaled_seriesValue_eq_fract_tail {g : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (N : ℕ) :
    Int.fract ((B : ℝ) ^ N * seriesValue g B) = Int.fract (seriesTail g B N) := by
  rw [scaled_seriesValue_eq_prefix_add_tail hB hs, Int.fract_natCast_add]

end
end LambertDigits.Digits.Foundation.Resonant
