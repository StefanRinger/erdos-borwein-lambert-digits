import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Series

/-!
# Removing integer terms from a convergent nonnegative series

Summability forces any dominated natural-number sequence to vanish eventually.
Its total is therefore an actual finite integer. This proves the exact
fractional-part identity for the carry-free resonant tail without assuming
that identity as an input.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter

noncomputable section

theorem summable_natCast_eventually_zero {c : ℕ → ℕ}
    (hc : Summable (fun n => (c n : ℝ))) : ∃ N, ∀ n ≥ N, c n = 0 := by
  have he : ∀ᶠ n in atTop, (c n : ℝ) < 1 :=
    hc.tendsto_atTop_zero.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun n hn => ?_⟩
  have hh : c n < 1 := by exact_mod_cast hN n hn
  omega

theorem summable_natCast_tsum_eq_finite {c : ℕ → ℕ}
    (hc : Summable (fun n => (c n : ℝ))) :
    ∃ N, (∑' n, (c n : ℝ)) = ((∑ n ∈ range N, c n : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := summable_natCast_eventually_zero hc
  refine ⟨N, ?_⟩
  have ht : (∑' j : ℕ, (c (j + N) : ℝ)) = 0 := by
    have hf : (fun j : ℕ => (c (j + N) : ℝ)) = fun _ => 0 := by
      funext j
      rw [hN (j + N) (by omega), Nat.cast_zero]
    rw [hf]
    simp
  rw [← hc.sum_add_tsum_nat_add N, ht, add_zero, Nat.cast_sum]

theorem fract_tsum_eq_fract_tsum_sub_nat {f : ℕ → ℝ} (hs : Summable f)
    (c : ℕ → ℕ) (hc : ∀ n, (c n : ℝ) ≤ f n) :
    Int.fract (∑' n, f n) = Int.fract (∑' n, (f n - (c n : ℝ))) := by
  have hsc : Summable (fun n => (c n : ℝ)) :=
    Summable.of_nonneg_of_le (fun n => Nat.cast_nonneg _) hc hs
  obtain ⟨N, hN⟩ := summable_natCast_tsum_eq_finite hsc
  rw [hs.tsum_sub hsc, hN, Int.fract_sub_natCast]

def removedPowerCarry (F j : ℕ) : ℕ :=
  if F < 2 * j then 0 else 2 ^ (F - 2 * j)

def carryFreeTail (f : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, if f (N + j + 1) < 2 * (j + 1) then
    (2 : ℝ) ^ f (N + j + 1) / (4 : ℝ) ^ (j + 1) else 0

theorem powerFourTerm_eq_integer {F j : ℕ} (h : 2 * j ≤ F) :
    (2 : ℝ) ^ F / (4 : ℝ) ^ j = ((2 ^ (F - 2 * j) : ℕ) : ℝ) := by
  have hfac : (2 : ℝ) ^ F = (2 : ℝ) ^ (F - 2 * j) * (4 : ℝ) ^ j := by
    calc
      (2 : ℝ) ^ F = (2 : ℝ) ^ ((F - 2 * j) + 2 * j) := by
        rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  rw [hfac, mul_div_cancel_right₀ _ (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

theorem removedPowerCarry_le (F j : ℕ) :
    (removedPowerCarry F j : ℝ) ≤ (2 : ℝ) ^ F / (4 : ℝ) ^ j := by
  by_cases h : F < 2 * j
  · simp only [removedPowerCarry, if_pos h, Nat.cast_zero]
    positivity
  · rw [removedPowerCarry, if_neg h, powerFourTerm_eq_integer (by omega)]

theorem carryFreeTerm_eq_sub_carry (F j : ℕ) :
    (if F < 2 * j then (2 : ℝ) ^ F / (4 : ℝ) ^ j else 0) =
      (2 : ℝ) ^ F / (4 : ℝ) ^ j - (removedPowerCarry F j : ℝ) := by
  by_cases h : F < 2 * j
  · simp [removedPowerCarry, h]
  · rw [if_neg h, removedPowerCarry, if_neg h,
      powerFourTerm_eq_integer (by omega), sub_self]

theorem summable_carryFreeTail_terms (f : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (2 : ℝ) ^ f n / (4 : ℝ) ^ n)) (N : ℕ) :
    Summable (fun j : ℕ => if f (N + j + 1) < 2 * (j + 1) then
      (2 : ℝ) ^ f (N + j + 1) / (4 : ℝ) ^ (j + 1) else 0) := by
  have hs' : Summable (fun n : ℕ => ((2 ^ f n : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
  have ht := summable_seriesTail_terms (g := fun n => 2 ^ f n) (by decide : 2 ≤ 4) hs' N
  have ht' : Summable (fun j : ℕ => (2 : ℝ) ^ f (N + j + 1) / (4 : ℝ) ^ (j + 1)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht
  apply Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) _ ht'
  intro j
  split_ifs
  · exact le_rfl
  · positivity

theorem fract_scaled_powerSeries_eq_carryFreeTail (f : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (2 : ℝ) ^ f n / (4 : ℝ) ^ n)) (N : ℕ) :
    Int.fract ((4 : ℝ) ^ N * seriesValue (fun n => 2 ^ f n) 4) =
      Int.fract (carryFreeTail f N) := by
  have hs' : Summable (fun n : ℕ => ((2 ^ f n : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
  have hfract := fract_scaled_seriesValue_eq_fract_tail (by decide : 2 ≤ 4) hs' N
  norm_num only [Nat.cast_ofNat] at hfract
  rw [hfract]
  have ht := summable_seriesTail_terms (g := fun n => 2 ^ f n) (by decide : 2 ≤ 4) hs' N
  have ht' : Summable (fun j : ℕ => (2 : ℝ) ^ f (N + j + 1) / (4 : ℝ) ^ (j + 1)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht
  unfold seriesTail carryFreeTail
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [fract_tsum_eq_fract_tsum_sub_nat ht'
    (fun j => removedPowerCarry (f (N + j + 1)) (j + 1))
    (fun j => removedPowerCarry_le (f (N + j + 1)) (j + 1))]
  congr 1
  apply tsum_congr
  intro j
  exact (carryFreeTerm_eq_sub_carry (f (N + j + 1)) (j + 1)).symm

end
end LambertDigits.Digits.Foundation.Resonant
