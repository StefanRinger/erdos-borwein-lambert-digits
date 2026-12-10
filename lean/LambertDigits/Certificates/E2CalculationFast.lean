import LambertDigits.Certificates.E2CalculationFoundations

/-! Sparse exact forms of the finite transition kernels. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2NatAt (C : ℕ) (w : Fin (C + 1) → ℕ) (n : ℕ) : ℕ :=
  if h : n ≤ C then w ⟨n, Nat.lt_succ_of_le h⟩ else 0

theorem e2Sum_nat_select (C : ℕ) (w : Fin (C + 1) → ℕ) (n : ℕ) :
    (∑ c : Fin (C + 1), if c.val = n then w c else 0) = e2NatAt C w n := by
  by_cases h : n ≤ C
  · let i : Fin (C + 1) := ⟨n, Nat.lt_succ_of_le h⟩
    have hi : ∀ c : Fin (C + 1), c.val = n ↔ c = i := by
      intro c
      simp [Fin.ext_iff, i]
    simp_rw [hi]
    simp [e2NatAt, h, i]
  · have hi : ∀ c : Fin (C + 1), c.val ≠ n := by
      intro c hc
      have hc' := c.is_lt
      omega
    simp [hi, e2NatAt, h]

def e2AddFast (C : ℕ) (left right : Fin (C + 1) → ℕ) (n : ℕ) : ℕ :=
  ∑ s : Fin (C + 1),
    if s.val ≤ n then left s * e2NatAt C right (n - s.val) else 0

theorem e2AddFast_eq_pairs (C : ℕ) (left right : Fin (C + 1) → ℕ) (n : ℕ) :
    e2AddFast C left right n =
      ∑ s : Fin (C + 1), ∑ c : Fin (C + 1),
        if s.val + c.val = n then left s * right c else 0 := by
  unfold e2AddFast
  apply Finset.sum_congr rfl
  intro s hs
  have hi (c : Fin (C + 1)) : s.val + c.val = n ↔ s.val ≤ n ∧ c.val = n - s.val := by
    omega
  by_cases h : s.val ≤ n
  · simp_rw [hi, h, true_and]
    rw [← e2Sum_nat_select, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs <;> simp
  · simp [hi, h]

def e2CarryFast (C : ℕ) (left right : Fin (C + 1) → ℕ) (n : ℕ) : ℕ :=
  e2AddFast C left right (2 * n) + e2AddFast C left right (2 * n + 1)

theorem e2IntegerKernel_carry_eq_fast (C : ℕ)
    (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) :
    e2IntegerKernel C (fun s c => (s + c) / 2) left right a =
      e2CarryFast C left right a.val := by
  unfold e2IntegerKernel e2CarryFast
  rw [e2AddFast_eq_pairs, e2AddFast_eq_pairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> simp_all <;> omega

def e2MulFast (C : ℕ) (left right : Fin (C + 1) → ℕ) (n : ℕ) : ℕ :=
  ∑ s : Fin (C + 1),
    if 0 < s.val ∧ n % s.val = 0 then left s * e2NatAt C right (n / s.val) else 0

theorem e2IntegerKernel_mul_eq_fast (C : ℕ)
    (left right : Fin (C + 1) → ℕ) (hleft : left 0 = 0) (a : Fin (C + 1)) :
    e2IntegerKernel C (fun s c => s * c) left right a =
      e2MulFast C left right a.val := by
  unfold e2IntegerKernel e2MulFast
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    simp [hleft]
  · have hpos : 0 < s.val := by
      have hne : s.val ≠ 0 := by
        intro h
        apply hs0
        exact Fin.ext h
      omega
    have hi (c : Fin (C + 1)) : s.val * c.val = a.val ↔
        a.val % s.val = 0 ∧ c.val = a.val / s.val := by
      constructor
      · intro h
        constructor
        · exact Nat.mod_eq_zero_of_dvd ⟨c.val, h.symm⟩
        · rw [← h, Nat.mul_div_cancel_left _ hpos]
      · intro h
        rw [h.2]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
    by_cases hd : a.val % s.val = 0
    · simp_rw [hi, hd, true_and]
      simp only [hpos, and_self, ite_true]
      rw [← e2Sum_nat_select, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      split_ifs <;> simp
    · simp [hi, hpos, hd]

def e2RoundedAdd (S C : ℕ) (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℕ :=
  e2AddFast C left right a.val / S

def e2RoundedCarry (S C : ℕ) (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℕ :=
  e2CarryFast C left right a.val / S

def e2RoundedMul (S C : ℕ) (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℕ :=
  e2MulFast C left right a.val / S

theorem e2RoundedAdd_eq (S C : ℕ) (left right : Fin (C + 1) → ℕ) :
    e2RoundedAdd S C left right = e2RoundedKernel S C (fun s c => s + c) left right := by
  funext a
  simp [e2RoundedAdd, e2RoundedKernel, e2AddFast_eq_pairs, e2IntegerKernel]

theorem e2RoundedCarry_eq (S C : ℕ) (left right : Fin (C + 1) → ℕ) :
    e2RoundedCarry S C left right = e2RoundedKernel S C (fun s c => (s + c) / 2) left right := by
  funext a
  simp [e2RoundedCarry, e2RoundedKernel, e2IntegerKernel_carry_eq_fast]

theorem e2RoundedMul_eq (S C : ℕ) (left right : Fin (C + 1) → ℕ) (hleft : left 0 = 0) :
    e2RoundedMul S C left right = e2RoundedKernel S C (fun s c => s * c) left right := by
  funext a
  simp [e2RoundedMul, e2RoundedKernel, e2IntegerKernel_mul_eq_fast C left right hleft]

end LambertDigits.Certificates
