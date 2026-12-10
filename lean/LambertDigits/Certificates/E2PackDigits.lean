import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! Exact base-power packing and recovery of finite nonnegative coefficient vectors. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

theorem e2_ofDigits_ofFn_eq_sum {N : ℕ} (b : ℕ) (f : Fin N → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin N, f i * b ^ i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
      simp only [Nat.cast_id, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring

theorem e2_ofDigits_ofFn_digit {N : ℕ} {b : ℕ} (hb : 0 < b)
    (f : Fin N → ℕ) (hf : ∀ i, f i < b) (j : Fin N) :
    (Nat.ofDigits b (List.ofFn f) / b ^ j.val) % b = f j := by
  have hd : ∀ x ∈ List.ofFn f, x < b := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hf i
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j.val hb (List.ofFn f) hd,
    List.drop_eq_getElem_cons (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem_ofFn, Nat.ofDigits_cons,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j)]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2_ofDigits_ofFn_eq_sum
#print axioms LambertDigits.Certificates.e2_ofDigits_ofFn_digit
