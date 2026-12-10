import LambertDigits.Certificates.E2CalculationFast

/-! A balanced evaluation tree for exactly the same finite sums.
Only the order of natural-number additions changes. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2BinarySum : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, base, f => f base
  | k + 1, base, f =>
      e2BinarySum k base f + e2BinarySum k (base + 2^k) f

theorem e2BinarySum_eq_range (k base : ℕ) (f : ℕ → ℕ) :
    e2BinarySum k base f = ∑ i ∈ range (2^k), f (base + i) := by
  induction k generalizing base with
  | zero => simp [e2BinarySum]
  | succ k ih =>
      simp only [e2BinarySum, ih, pow_succ, Nat.mul_two,
        Finset.sum_range_add, Nat.add_assoc]

def e2BinaryFinSum (k : ℕ) (f : Fin (2^k) → ℕ) : ℕ :=
  e2BinarySum k 0 (fun n => if h : n < 2^k then f ⟨n,h⟩ else 0)

theorem e2BinaryFinSum_eq (k : ℕ) (f : Fin (2^k) → ℕ) :
    e2BinaryFinSum k f = ∑ i, f i := by
  unfold e2BinaryFinSum
  rw [e2BinarySum_eq_range]
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    if h : n < 2^k then f ⟨n,h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [dif_pos i.isLt]

def e2AddBinary512 (left right : Fin 512 → ℕ) (n : ℕ) : ℕ :=
  e2BinaryFinSum 9 (fun s =>
    if s.val ≤ n then left s * e2NatAt 511 right (n - s.val) else 0)

theorem e2AddBinary512_eq (left right : Fin 512 → ℕ) (n : ℕ) :
    e2AddBinary512 left right n = e2AddFast 511 left right n := by
  unfold e2AddBinary512 e2AddFast
  exact e2BinaryFinSum_eq 9 _

def e2RoundedAddBinary512 (S : ℕ) (left right : Fin 512 → ℕ)
    (a : Fin 512) : ℕ := e2AddBinary512 left right a.val / S

theorem e2RoundedAddBinary512_eq (S : ℕ) (left right : Fin 512 → ℕ) :
    e2RoundedAddBinary512 S left right = e2RoundedAdd S 511 left right := by
  funext a
  unfold e2RoundedAddBinary512 e2RoundedAdd
  rw [e2AddBinary512_eq]

def e2RoundedCarryBinary512 (S : ℕ) (left right : Fin 512 → ℕ)
    (a : Fin 512) : ℕ :=
  (e2AddBinary512 left right (2*a.val) +
    e2AddBinary512 left right (2*a.val+1)) / S

theorem e2RoundedCarryBinary512_eq (S : ℕ) (left right : Fin 512 → ℕ) :
    e2RoundedCarryBinary512 S left right = e2RoundedCarry S 511 left right := by
  funext a
  unfold e2RoundedCarryBinary512 e2RoundedCarry e2CarryFast
  rw [e2AddBinary512_eq, e2AddBinary512_eq]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2BinaryFinSum_eq
#print axioms LambertDigits.Certificates.e2RoundedCarryBinary512_eq
