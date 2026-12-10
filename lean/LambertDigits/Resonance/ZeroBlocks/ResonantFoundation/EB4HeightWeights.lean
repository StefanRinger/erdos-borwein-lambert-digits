import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.EB4HeightMean

/-!
# The sharp arithmetic EB(4) height weight

The coefficient mass is at most 3/2, not merely the generic 3K bound.
This literal finite divisor weight therefore preserves the L=512 constants
when used in the global arithmetic Rankin and factorial-tail estimates.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def eb4HeightWeightIndex (T E : ℕ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (smallPrimeWindow T).disjSum ((smallPrimeWindow T) ×ˢ Icc 2 ((E - 1) / 2))

def eb4HeightWeightDivisor : ℕ ⊕ (ℕ × ℕ) → ℕ
  | Sum.inl p => p ^ 2
  | Sum.inr pk => pk.1 ^ (2 * pk.2)

def eb4HeightWeightCoefficient : ℕ ⊕ (ℕ × ℕ) → ℝ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

theorem eb4HeightWeightCoefficient_nonneg (i : ℕ ⊕ (ℕ × ℕ)) :
    0 ≤ eb4HeightWeightCoefficient i := by
  cases i <;> norm_num [eb4HeightWeightCoefficient]

theorem eb4HeightWeightDivisor_pos {T E : ℕ} {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ eb4HeightWeightIndex T E) : 0 < eb4HeightWeightDivisor i := by
  cases i with
  | inl p =>
    have hp : p ∈ smallPrimeWindow T := by simpa [eb4HeightWeightIndex] using hi
    exact pow_pos (mem_smallPrimeWindow.mp hp).1.pos _
  | inr pk =>
    have hp : pk.1 ∈ smallPrimeWindow T := by
      have hh : pk ∈ (smallPrimeWindow T) ×ˢ Icc 2 ((E - 1) / 2) := by
        simpa [eb4HeightWeightIndex] using hi
      exact (mem_product.mp hh).1
    exact pow_pos (mem_smallPrimeWindow.mp hp).1.pos _

theorem eb4HeightWeightDivisor_coprime {T E p : ℕ} (hp : Nat.Prime p)
    (hpT : T < p) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ eb4HeightWeightIndex T E) : Nat.Coprime p (eb4HeightWeightDivisor i) := by
  cases i with
  | inl q =>
    have hq : q ∈ smallPrimeWindow T := by simpa [eb4HeightWeightIndex] using hi
    have hqq := mem_smallPrimeWindow.mp hq
    exact ((Nat.coprime_primes hp hqq.1).mpr (by omega)).pow_right _
  | inr qk =>
    have hq : qk.1 ∈ smallPrimeWindow T := by
      have hh : qk ∈ (smallPrimeWindow T) ×ˢ Icc 2 ((E - 1) / 2) := by
        simpa [eb4HeightWeightIndex] using hi
      exact (mem_product.mp hh).1
    have hqq := mem_smallPrimeWindow.mp hq
    exact ((Nat.coprime_primes hp hqq.1).mpr (by omega)).pow_right _

theorem eb4HeightWeight_eq (T E a : ℕ) (hE : 3 ≤ E) :
    divisorWeight (eb4HeightWeightIndex T E) eb4HeightWeightDivisor
      eb4HeightWeightCoefficient a = (cappedEB4HeightWeight T (fun _ => E) a : ℝ) := by
  unfold divisorWeight eb4HeightWeightIndex
  rw [sum_disjSum, sum_product]
  simp only [eb4HeightWeightDivisor, eb4HeightWeightCoefficient]
  unfold cappedEB4HeightWeight
  rw [Nat.cast_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [cappedEB4HeightLocal_eq_indicators (mem_smallPrimeWindow.mp hp).1 hE]
  congr 1
  by_cases hd : p ^ 2 ∣ a <;> simp only [hd, if_true, if_false, mul_one, mul_zero]

theorem eb4HeightWeightMass_eq (T E : ℕ) :
    divisorWeightMass (eb4HeightWeightIndex T E) eb4HeightWeightDivisor
      eb4HeightWeightCoefficient =
        ∑ p ∈ smallPrimeWindow T,
          (2 / (p : ℝ) ^ 2 + ∑ k ∈ Icc 2 ((E - 1) / 2), 1 / (p : ℝ) ^ (2 * k)) := by
  unfold divisorWeightMass eb4HeightWeightIndex
  rw [sum_disjSum, sum_product]
  simp only [eb4HeightWeightDivisor, eb4HeightWeightCoefficient, Nat.cast_pow]
  exact (sum_add_distrib).symm

theorem eb4HeightWeightMass_le (T E : ℕ) :
    divisorWeightMass (eb4HeightWeightIndex T E) eb4HeightWeightDivisor
      eb4HeightWeightCoefficient ≤ (3 / 2 : ℝ) := by
  rw [eb4HeightWeightMass_eq]
  apply le_trans _ (sum_smallPrime_EB4_height_le_three_halves T)
  apply sum_le_sum
  intro p hp
  simp_rw [pow_mul]
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
  exact two_plus_geometric_le (by nlinarith : 1 < (p : ℝ) ^ 2) _

theorem eb4_smallHeight_le_divisorWeight (T X : ℕ) {m : ℕ} (hm : m ∈ Ioc 0 X) :
    (smallHeight (fun v => v + 1) 2 m T : ℝ) ≤
      divisorWeight (eb4HeightWeightIndex T (X + 3)) eb4HeightWeightDivisor
        eb4HeightWeightCoefficient m := by
  have hQ := smallHeightModulus_spec T (show 0 < X + 3 by omega)
  have heq := smallHeight_eq_capped (fun v => v + 1) 2 (Nat.ne_of_gt (mem_Ioc.mp hm).1)
    hQ (Nat.ModEq.refl m) (noSmallOverflow_of_prefix hm)
  rw [heq, eb4HeightWeight_eq T (X + 3) m (by omega)]
  exact_mod_cast cappedEB4Height_le_weight T (fun _ => X + 3) m

end LambertDigits.Digits.Foundation.Resonant
