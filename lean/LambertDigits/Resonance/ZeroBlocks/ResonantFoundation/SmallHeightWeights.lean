import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightGrowth
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedRankin

/-!
# Finite divisor weights for the actual small-prime height

On a positive prefix m<=X a cap X+3 exceeds every prime valuation.
The resulting finite prime-power indicators give an exact divisor-weight
majorant, a uniformly bounded coefficient mass, and automatic coprimality
with every prime above T.  No regularity event is needed for this bound.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def smallHeightWeightIndex (T E : ℕ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (smallPrimeWindow T).disjSum ((smallPrimeWindow T) ×ˢ Icc 3 (E - 1))

def smallHeightWeightDivisor : ℕ ⊕ (ℕ × ℕ) → ℕ
  | Sum.inl p => p ^ 2
  | Sum.inr pk => pk.1 ^ pk.2

def smallHeightWeightCoefficient (K : ℕ) : ℕ ⊕ (ℕ × ℕ) → ℝ
  | Sum.inl _ => 2 * K
  | Sum.inr _ => K

theorem smallHeightWeightCoefficient_nonneg (K : ℕ) (i : ℕ ⊕ (ℕ × ℕ)) :
    0 ≤ smallHeightWeightCoefficient K i := by
  cases i <;> simp only [smallHeightWeightCoefficient] <;> positivity

theorem smallHeightWeightDivisor_pos {T E : ℕ} {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ smallHeightWeightIndex T E) : 0 < smallHeightWeightDivisor i := by
  cases i with
  | inl p =>
    have hp : p ∈ smallPrimeWindow T := by simpa [smallHeightWeightIndex] using hi
    exact pow_pos (mem_smallPrimeWindow.mp hp).1.pos _
  | inr pk =>
    have hp : pk.1 ∈ smallPrimeWindow T := by
      have hh : pk ∈ (smallPrimeWindow T) ×ˢ Icc 3 (E - 1) := by
        simpa [smallHeightWeightIndex] using hi
      exact (mem_product.mp hh).1
    exact pow_pos (mem_smallPrimeWindow.mp hp).1.pos _

theorem smallHeightWeightDivisor_coprime {T E p : ℕ} (hp : Nat.Prime p)
    (hpT : T < p) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ smallHeightWeightIndex T E) : Nat.Coprime p (smallHeightWeightDivisor i) := by
  cases i with
  | inl q =>
    have hq : q ∈ smallPrimeWindow T := by simpa [smallHeightWeightIndex] using hi
    have hqq := mem_smallPrimeWindow.mp hq
    exact ((Nat.coprime_primes hp hqq.1).mpr (by omega)).pow_right _
  | inr qk =>
    have hq : qk.1 ∈ smallPrimeWindow T := by
      have hh : qk ∈ (smallPrimeWindow T) ×ˢ Icc 3 (E - 1) := by
        simpa [smallHeightWeightIndex] using hi
      exact (mem_product.mp hh).1
    have hqq := mem_smallPrimeWindow.mp hq
    exact ((Nat.coprime_primes hp hqq.1).mpr (by omega)).pow_right _

theorem smallHeightWeight_eq (T E K a : ℕ) (hE : 3 ≤ E) :
    divisorWeight (smallHeightWeightIndex T E) smallHeightWeightDivisor
      (smallHeightWeightCoefficient K) a =
        (K : ℝ) * (cappedSmallRepeatedWeight T (fun _ => E) a : ℝ) := by
  unfold divisorWeight smallHeightWeightIndex
  rw [sum_disjSum, sum_product]
  simp only [smallHeightWeightDivisor, smallHeightWeightCoefficient]
  unfold cappedSmallRepeatedWeight
  rw [Nat.cast_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [cappedRepeatedWeight_eq_indicators (mem_smallPrimeWindow.mp hp).1 hE]
  rw [mul_add, mul_sum]
  congr 1
  · by_cases hd : p ^ 2 ∣ a <;> simp [hd] <;> ring
  · apply sum_congr rfl
    intro k hk
    by_cases hd : p ^ k ∣ a <;> simp [hd]

theorem smallHeightWeightMass_eq (T E K : ℕ) :
    divisorWeightMass (smallHeightWeightIndex T E) smallHeightWeightDivisor
      (smallHeightWeightCoefficient K) =
        (K : ℝ) * (∑ p ∈ smallPrimeWindow T,
          (2 / (p : ℝ) ^ 2 + ∑ k ∈ Icc 3 (E - 1), 1 / (p : ℝ) ^ k)) := by
  unfold divisorWeightMass smallHeightWeightIndex
  rw [sum_disjSum, sum_product]
  simp only [smallHeightWeightDivisor, smallHeightWeightCoefficient, Nat.cast_pow]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k hk
    ring

theorem smallHeightWeightMass_le (T E K : ℕ) :
    divisorWeightMass (smallHeightWeightIndex T E) smallHeightWeightDivisor
      (smallHeightWeightCoefficient K) ≤ 3 * K := by
  rw [smallHeightWeightMass_eq]
  have hs : (∑ p ∈ smallPrimeWindow T,
      (2 / (p : ℝ) ^ 2 + ∑ k ∈ Icc 3 (E - 1), 1 / (p : ℝ) ^ k)) ≤ 3 := by
    calc
      _ ≤ ∑ p ∈ smallPrimeWindow T, 3 / (p : ℝ) ^ 2 :=
        sum_le_sum fun p hp => repeated_geometric_le (mem_smallPrimeWindow.mp hp).1.two_le E
      _ = 3 * (∑ p ∈ smallPrimeWindow T, 1 / (p : ℝ) ^ 2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ 3 := by nlinarith [sum_smallPrime_inv_sq_le_three_quarters T]
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)
  simpa only [mul_comm] using hh

def smallHeightModulus (T E : ℕ) : ℕ := ∏ p ∈ smallPrimeWindow T, p ^ E

theorem smallHeightModulus_spec (T : ℕ) {E : ℕ} (hE : 0 < E) :
    SmallPrimeModulus T (fun _ => E) (smallHeightModulus T E) := by
  intro p hp
  exact ⟨hE, dvd_prod_of_mem (fun q : ℕ => q ^ E) hp⟩

theorem noSmallOverflow_of_prefix {X m T : ℕ} (hm : m ∈ Ioc 0 X) :
    NoSmallOverflow T (fun _ => X + 3) m := by
  intro p hp hdiv
  dsimp only at hdiv
  have hprime := (mem_smallPrimeWindow.mp hp).1
  have hbound := Nat.le_of_dvd (mem_Ioc.mp hm).1 hdiv
  have hmX := (mem_Ioc.mp hm).2
  have hx : X < 2 ^ X := Nat.lt_two_pow_self
  have hpows : 2 ^ X ≤ p ^ (X + 3) :=
    (Nat.pow_le_pow_left hprime.two_le X).trans
      (Nat.pow_le_pow_right hprime.pos (by omega))
  omega

theorem smallHeight_le_divisorWeight (G : ℕ → ℕ) (c K T X : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {m : ℕ} (hm : m ∈ Ioc 0 X) :
    (smallHeight G c m T : ℝ) ≤
      divisorWeight (smallHeightWeightIndex T (X + 3)) smallHeightWeightDivisor
        (smallHeightWeightCoefficient K) m := by
  have hQ := smallHeightModulus_spec T (show 0 < X + 3 by omega)
  have heq := smallHeight_eq_capped G c (Nat.ne_of_gt (mem_Ioc.mp hm).1)
    hQ (Nat.ModEq.refl m) (noSmallOverflow_of_prefix hm)
  rw [heq, smallHeightWeight_eq T (X + 3) K m (by omega)]
  exact_mod_cast cappedSmallHeight_le_repeatedWeight G c K T (fun _ => X + 3) hc hG m

end LambertDigits.Digits.Foundation.Resonant
