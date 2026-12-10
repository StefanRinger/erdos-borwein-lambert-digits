import LambertDigits.Certificates.E2PackDigits
import LambertDigits.Certificates.E2CalculationConvolutions

/-!
# Exact Kronecker packing of nonnegative integer convolutions

A base larger than every convolution coefficient prevents carries between
packed coordinates. One multiplication of natural numbers then certifies an
entire additive convolution. All decoding remains ordinary kernel arithmetic.
-/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2Pack (b N : ℕ) (w : Fin N → ℕ) : ℕ :=
  Nat.ofDigits b (List.ofFn w)

def e2NatConvolution (N : ℕ) (w v : Fin N → ℕ) (k : Fin (2 * N)) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = k.val then w i * v j else 0

theorem e2Pack_eq_sum (b N : ℕ) (w : Fin N → ℕ) :
    e2Pack b N w = ∑ i : Fin N, w i * b ^ i.val :=
  e2_ofDigits_ofFn_eq_sum b w

theorem e2Pack_convolution (b N : ℕ) (w v : Fin N → ℕ) :
    e2Pack b (2 * N) (e2NatConvolution N w v) = e2Pack b N w * e2Pack b N v := by
  simp only [e2Pack_eq_sum, e2NatConvolution, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  let k : Fin (2 * N) := ⟨i.val + j.val, by omega⟩
  have hk (a : Fin (2 * N)) : i.val + j.val = a.val ↔ a = k := by
    simp [k, Fin.ext_iff, eq_comm]
  simp only [hk, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · simp [k, pow_add]
    <;> ring
  · intro a ha hak
    simp [hak]
  · simp

theorem e2NatConvolution_lt (N S b : ℕ) (w v : Fin N → ℕ)
    (hw : ∀ i, w i ≤ S) (hv : ∀ i, v i ≤ S)
    (hb : N * (N * (S * S)) < b) (k : Fin (2 * N)) :
    e2NatConvolution N w v k < b := by
  apply lt_of_le_of_lt _ hb
  calc
    e2NatConvolution N w v k ≤ ∑ i : Fin N, ∑ j : Fin N, S * S := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact Nat.mul_le_mul (hw i) (hv j)
      · exact Nat.zero_le _
    _ = N * (N * (S * S)) := by simp

theorem e2NatConvolution_eq_packed_digit (N S b : ℕ) (w v : Fin N → ℕ)
    (hb0 : 0 < b) (hw : ∀ i, w i ≤ S) (hv : ∀ i, v i ≤ S)
    (hb : N * (N * (S * S)) < b) (k : Fin (2 * N)) :
    e2NatConvolution N w v k =
      (e2Pack b N w * e2Pack b N v / b ^ k.val) % b := by
  rw [← e2Pack_convolution]
  exact (e2_ofDigits_ofFn_digit hb0 (e2NatConvolution N w v)
    (e2NatConvolution_lt N S b w v hw hv hb) k).symm

theorem e2CarryNumerator_eq_two_convolution (C : ℕ)
    (w v : Fin (C + 1) → ℕ) (q : Fin (C + 1)) :
    (∑ i : Fin (C + 1), ∑ j : Fin (C + 1),
      if (i.val + j.val) / 2 = q.val then w i * v j else 0) =
      e2NatConvolution (C + 1) w v ⟨2 * q.val, by omega⟩ +
      e2NatConvolution (C + 1) w v ⟨2 * q.val + 1, by omega⟩ := by
  simp only [e2NatConvolution, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> omega

def e2PackedCarry (b S C : ℕ) (w v : Fin (C + 1) → ℕ)
    (q : Fin (C + 1)) : ℕ :=
  let z := e2Pack b (C + 1) w * e2Pack b (C + 1) v
  ((z / b ^ (2 * q.val)) % b + (z / b ^ (2 * q.val + 1)) % b) / S

theorem e2PackedCarry_eq (b S C : ℕ) (w v : Fin (C + 1) → ℕ)
    (hb0 : 0 < b) (hw : ∀ i, w i ≤ S) (hv : ∀ i, v i ≤ S)
    (hb : (C + 1) * ((C + 1) * (S * S)) < b) :
    e2PackedCarry b S C w v = e2RoundedCarry S C w v := by
  funext q
  rw [e2RoundedCarry_eq]
  unfold e2RoundedKernel e2IntegerKernel
  rw [e2CarryNumerator_eq_two_convolution,
    e2NatConvolution_eq_packed_digit (C + 1) S b w v hb0 hw hv hb,
    e2NatConvolution_eq_packed_digit (C + 1) S b w v hb0 hw hv hb]
  rfl

def e2PackedAdd (b S C : ℕ) (w v : Fin (C + 1) → ℕ)
    (q : Fin (C + 1)) : ℕ :=
  ((e2Pack b (C + 1) w * e2Pack b (C + 1) v / b ^ q.val) % b) / S

theorem e2PackedAdd_eq (b S C : ℕ) (w v : Fin (C + 1) → ℕ)
    (hb0 : 0 < b) (hw : ∀ i, w i ≤ S) (hv : ∀ i, v i ≤ S)
    (hb : (C + 1) * ((C + 1) * (S * S)) < b) :
    e2PackedAdd b S C w v = e2RoundedAdd S C w v := by
  funext q
  rw [e2RoundedAdd_eq]
  unfold e2RoundedKernel
  have h := e2NatConvolution_eq_packed_digit (C + 1) S b w v hb0 hw hv hb
    ⟨q.val, by omega⟩
  change _ = e2NatConvolution (C + 1) w v ⟨q.val, by omega⟩ / S
  rw [h]
  rfl

#print axioms e2Pack_convolution
#print axioms e2PackedCarry_eq
#print axioms e2PackedAdd_eq

end LambertDigits.Certificates
