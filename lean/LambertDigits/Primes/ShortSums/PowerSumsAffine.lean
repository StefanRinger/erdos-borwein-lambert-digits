import LambertDigits.Primes.ShortSums.PowerSumsJacobi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Translation and dilation of the Vinogradov system

The binomial calculation is established in complete finite form.
Degree zero agrees automatically because the tuples have equal lengths.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Binomial translation preserves equal moments through degree `k`. -/
theorem sum_pow_add_eq_of_sum_pow_eq {R : Type*} [CommSemiring R]
    {s k : ℕ} (x y : Fin s → R) (c : R)
    (hmom : ∀ j : ℕ, j ≤ k → (∑ i, x i ^ j) = ∑ i, y i ^ j)
    {j : ℕ} (hj : j ≤ k) :
    (∑ i, (x i + c) ^ j) = ∑ i, (y i + c) ^ j := by
  simp_rw [add_pow]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [← Finset.sum_mul]
  rw [hmom m (by have := Finset.mem_range.mp hm; omega)]

/-- Translation of the first `k` positive moments. -/
theorem powerSums_translate {R : Type*} [CommSemiring R] {s k : ℕ}
    (x y : Fin s → R) (c : R)
    (hmom : ∀ j : Fin k, powerSum x j.val = powerSum y j.val) :
    ∀ j : Fin k,
      powerSum (fun i => x i + c) j.val = powerSum (fun i => y i + c) j.val := by
  intro j
  apply sum_pow_add_eq_of_sum_pow_eq x y c (k := k) ?_ (Nat.succ_le_of_lt j.isLt)
  intro m hm
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm1 : 1 ≤ m := by omega
    have hmk : m - 1 < k := by omega
    simpa [powerSum, Nat.sub_add_cancel hm1] using hmom ⟨m - 1, hmk⟩

theorem powerSums_translate_iff {R : Type*} [CommRing R] {s k : ℕ}
    (x y : Fin s → R) (c : R) :
    (∀ j : Fin k, powerSum (fun i => x i + c) j.val =
      powerSum (fun i => y i + c) j.val) ↔
        ∀ j : Fin k, powerSum x j.val = powerSum y j.val := by
  constructor
  · intro hmom
    simpa using powerSums_translate (fun i => x i + c) (fun i => y i + c) (-c) hmom
  · exact powerSums_translate x y c

theorem powerSum_const_mul {R : Type*} [CommSemiring R] {s : ℕ}
    (x : Fin s → R) (d : R) (j : ℕ) :
    powerSum (fun i => d * x i) j = d ^ (j + 1) * powerSum x j := by
  simp [powerSum, mul_pow, Finset.mul_sum]

theorem powerSums_const_mul_iff {R : Type*} [CommRing R] [IsDomain R]
    {s k : ℕ} (x y : Fin s → R) {d : R} (hd : d ≠ 0) :
    (∀ j : Fin k, powerSum (fun i => d * x i) j.val =
      powerSum (fun i => d * y i) j.val) ↔
        ∀ j : Fin k, powerSum x j.val = powerSum y j.val := by
  simp_rw [powerSum_const_mul]
  constructor
  · intro h j
    exact mul_left_cancel₀ (pow_ne_zero _ hd) (h j)
  · intro h j
    rw [h j]

theorem powerSums_affine_iff {R : Type*} [CommRing R] [IsDomain R]
    {s k : ℕ} (x y : Fin s → R) (c : R) {d : R} (hd : d ≠ 0) :
    (∀ j : Fin k, powerSum (fun i => d * x i + c) j.val =
      powerSum (fun i => d * y i + c) j.val) ↔
        ∀ j : Fin k, powerSum x j.val = powerSum y j.val := by
  rw [powerSums_translate_iff, powerSums_const_mul_iff x y hd]

end LambertDigits.Primes.ShortSums
