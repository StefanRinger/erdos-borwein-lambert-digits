import LambertDigits.Primes.ShortSums.KorobovDifferences

/-! # Exact frequency and difference boxes for the complete power system -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem tuple_power_frequency_bounds {k m r : ℕ} (x : Fin r → Fin m) (j : Fin k) :
    (r : ℤ) ≤ tupleFrequency (powerFrequency k m) x j ∧
      tupleFrequency (powerFrequency k m) x j ≤ (r * m ^ (j.val + 1) : ℕ) := by
  have hterm (i : Fin r) :
      (1 : ℤ) ≤ (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) ∧
      (((x i).val + 1 : ℕ) : ℤ) ^ (j.val + 1) ≤ (m : ℤ) ^ (j.val + 1) := by
    constructor
    · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ (x i).val + 1 by omega))
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt (x i).isLt
  have hlo := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => (hterm i).1)
  have hhi := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => (hterm i).2)
  constructor
  · simpa only [tupleFrequency, powerFrequency, Finset.sum_apply, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using hlo
  · simpa only [tupleFrequency, powerFrequency, Finset.sum_apply, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow] using hhi

theorem mem_tuple_power_frequency_bounds {k m r : ℕ} {c : Fin k → ℤ}
    (hc : c ∈ tupleFrequencies (powerFrequency k m) r) (j : Fin k) :
    (r : ℤ) ≤ c j ∧ c j ≤ (r * m ^ (j.val + 1) : ℕ) := by
  classical
  letI : DecidableEq (Fin k → ℤ) := Classical.decEq _
  obtain ⟨x, _, rfl⟩ := mem_image.mp hc
  exact tuple_power_frequency_bounds x j

theorem mem_difference_power_frequency_bounds {k m s : ℕ} (hm : 1 ≤ m)
    {d : Fin k → ℤ} (hd : d ∈ differenceFrequencies (powerFrequency k m) s) (j : Fin k) :
    |d j| ≤ (s * (m ^ (j.val + 1) - 1) : ℕ) := by
  classical
  letI : DecidableEq (Fin k → ℤ) := Classical.decEq _
  obtain ⟨xy, _, rfl⟩ := mem_image.mp hd
  have hx := tuple_power_frequency_bounds xy.1 j
  have hy := tuple_power_frequency_bounds xy.2 j
  have hpow : 1 ≤ m ^ (j.val + 1) := one_le_pow₀ hm
  simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_one]
  rw [abs_le]
  constructor <;> push_cast at hx hy ⊢ <;> nlinarith

#print axioms tuple_power_frequency_bounds
#print axioms mem_difference_power_frequency_bounds

end LambertDigits.Primes.ShortSums
