import LambertDigits.Digits.Foundation.BinaryObstruction.Definitions
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Elementary binary digit costs

The addition inequality is a short consequence of Legendre's finite factorial
identity and divisibility of factorial products.  All the remaining estimates
are elementary consequences of the binary recursion.
-/

open Finset

namespace LambertDigits.Digits.Foundation.BinaryObstruction

@[simp] theorem bitSum_zero : bitSum 0 = 0 := by
  simp [bitSum]

@[simp] theorem bitSum_one : bitSum 1 = 1 := by
  simp [bitSum]

theorem bitSum_le (n : ℕ) : bitSum n ≤ n :=
  Nat.digit_sum_le 2 n

theorem bitSum_rec (n : ℕ) : bitSum n = n % 2 + bitSum (n / 2) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [bitSum, Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn),
      List.sum_cons]

theorem bitSum_add_le (m n : ℕ) : bitSum (m + n) ≤ bitSum m + bitSum n := by
  have hm := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
  have hn := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  have hmn := Nat.sub_one_mul_factorization_factorial (n := m + n) Nat.prime_two
  have hdiv := Nat.factorial_mul_factorial_dvd_factorial_add m n
  have hfac := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero (m + n))).2 hdiv 2
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n),
    Finsupp.add_apply] at hfac
  simp only [Nat.reduceSub, one_mul] at hm hn hmn
  have hbm := bitSum_le m
  have hbn := bitSum_le n
  have hbs := bitSum_le (m + n)
  simp only [bitSum] at hbm hbn hbs ⊢
  omega

theorem bitSum_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    bitSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, bitSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (bitSum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem bitSum_two_pow_mul (k n : ℕ) : bitSum (2 ^ k * n) = bitSum n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [bitSum, Nat.digits_base_pow_mul (by decide : 1 < 2)
      (Nat.pos_of_ne_zero hn)]

theorem bitSum_two_mul (n : ℕ) : bitSum (2 * n) = bitSum n := by
  simpa using bitSum_two_pow_mul 1 n

theorem bitSum_mul_le (m n : ℕ) : bitSum (m * n) ≤ bitSum m * bitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · simp [hn]
      have hq : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hrec := ih (n / 2) hq
      have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hrem : bitSum (m * (n % 2)) = bitSum m * (n % 2) := by
        rcases hr with hr | hr <;> simp [hr]
      have heq : m * n = m * (n % 2) + 2 * (m * (n / 2)) := by
        calc
          m * n = m * (n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
          _ = m * (n % 2) + 2 * (m * (n / 2)) := by ring
      calc
        bitSum (m * n) = bitSum (m * (n % 2) + 2 * (m * (n / 2))) := by rw [heq]
        _ ≤ bitSum (m * (n % 2)) + bitSum (2 * (m * (n / 2))) := bitSum_add_le _ _
        _ = bitSum m * (n % 2) + bitSum (m * (n / 2)) := by rw [hrem, bitSum_two_mul]
        _ ≤ bitSum m * (n % 2) + bitSum m * bitSum (n / 2) := Nat.add_le_add_left hrec _
        _ = bitSum m * bitSum n := by rw [← Nat.mul_add, ← bitSum_rec]

theorem bitSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    bitSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, bitSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (bitSum_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem bitSum_succ_le_half (v : ℕ) : bitSum (v + 1) ≤ 1 + v / 2 := by
  rw [bitSum_rec]
  have hq := bitSum_le ((v + 1) / 2)
  omega

theorem bitSum_ofDigits (L : List ℕ) (hL : ∀ a ∈ L, a < 2) :
    bitSum (Nat.ofDigits 2 L) = L.sum := by
  exact Nat.sum_digits_ofDigits_eq_sum (by decide) ⟨rfl, hL⟩

theorem bitSum_mod_add_div (k n : ℕ) :
    bitSum (n % 2 ^ k) + bitSum (n / 2 ^ k) = bitSum n := by
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 2),
    Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 2)]
  rw [bitSum_ofDigits _ (fun a ha => Nat.digits_lt_base (by decide)
      (List.mem_of_mem_take ha)),
    bitSum_ofDigits _ (fun a ha => Nat.digits_lt_base (by decide)
      (List.mem_of_mem_drop ha))]
  simpa [bitSum, ← List.sum_append] using congrArg List.sum
    (List.take_append_drop k (Nat.digits 2 n))

end LambertDigits.Digits.Foundation.BinaryObstruction
