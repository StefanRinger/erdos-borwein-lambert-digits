import LambertDigits.NumberFields.Galois.ResonanceArithmetic
import LambertDigits.Binary.ProxyIdentity

/-!
# Exact type weights relative to the active prime-factor count

Every inactive positive local factor is multiplied by a. The fully
active data serve only to reuse the existing rational type encoding.
Their weight is exactly g(n)/a^ω₀(n), not the weight of a fully active
series claimed to be identical.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
namespace PartiallyActiveFactors
variable {a : ℕ} (d : PartiallyActiveFactors a)

def inactiveExponent (p v : ℕ) : ℕ := if p ∉ d.P₀ ∧ v ≠ 0 then 1 else 0

theorem inactiveExponent_le (p v : ℕ) : d.inactiveExponent p v ≤ v := by
  unfold inactiveExponent
  split_ifs <;> omega

def compensated : LambertDigits.Binary.GeneralLocalData a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  G := fun p v => (a : ℤ) ^ d.inactiveExponent p v * d.G p v
  H := fun p v => (a : ℤ) ^ d.inactiveExponent p v * d.H p v
  G_zero := by
    intro p hp hS
    simp [inactiveExponent, d.G_zero p hp hS]
  G_one := by
    intro p hp hS
    by_cases hP : p ∈ d.P₀
    · simp [inactiveExponent, hP, d.G_one_active p hP]
    · simp [inactiveExponent, hP, d.G_one_inactive p hp hS hP]
  H_zero := by intro p hp; simpa [inactiveExponent] using d.H_zero p hp
  K := (a : ℝ) * d.K
  two_le_K := by
    have ha : (2 : ℝ) ≤ a := by exact_mod_cast d.two_le_a
    nlinarith [d.two_le_K]
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg a) _), mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (by have := d.two_le_a; omega : 1 ≤ a))
      (d.inactiveExponent_le p v)) (d.G_growth p hp hS v) (abs_nonneg _)
      (pow_nonneg (Nat.cast_nonneg a) v)
  H_growth := by
    intro p hp v
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg a) _), mul_pow]
    calc
      _ ≤ (a : ℝ) ^ v * (d.C p * d.K ^ v) :=
        mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (by have := d.two_le_a; omega : 1 ≤ a))
          (d.inactiveExponent_le p v)) (d.H_growth p hp v) (abs_nonneg _)
          (pow_nonneg (Nat.cast_nonneg a) v)
      _ = _ := by ring

theorem coeff_eq_prod_union (n : ℕ) :
    d.coeff n = ∏ p ∈ d.S₀ ∪ n.primeFactors, d.localFactor p (n.factorization p) := by
  unfold coeff
  have hH : (∏ p ∈ d.S₀, d.H p (n.factorization p)) =
      ∏ p ∈ d.S₀, d.localFactor p (n.factorization p) :=
    prod_congr rfl (fun p hp => by simp only [localFactor, if_pos hp])
  have hG : (∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p)) =
      ∏ p ∈ n.primeFactors \ d.S₀, d.localFactor p (n.factorization p) := by
    rw [Nat.support_factorization]
    exact prod_congr rfl (fun p hp => by simp only [localFactor, if_neg (mem_sdiff.mp hp).2])
  rw [hH, hG, ← prod_union disjoint_sdiff_self_right]
  congr 1
  ext p
  simp only [mem_union, mem_sdiff]
  tauto

theorem compensated_localFactor (p v : ℕ) :
    d.compensated.localFactor p v = (a : ℤ) ^ d.inactiveExponent p v * d.localFactor p v := by
  by_cases hS : p ∈ d.S₀ <;>
    simp only [LambertDigits.Binary.GeneralLocalData.localFactor, compensated, localFactor, hS, ↓reduceIte]

theorem inactiveExponent_sum (n : ℕ) :
    (∑ p ∈ d.S₀ ∪ n.primeFactors, d.inactiveExponent p (n.factorization p)) =
      (n.primeFactors.filter (fun p => p ∉ d.P₀)).card := by
  unfold inactiveExponent
  rw [sum_boole]
  apply congrArg card
  ext p
  have hpf : p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨_, hP, hv⟩
    exact ⟨hpf.mpr hv, hP⟩
  · rintro ⟨hp, hP⟩
    exact ⟨Or.inr hp, hP, hpf.mp hp⟩

theorem compensated_coeff (n : ℕ) :
    d.compensated.coeff n =
      (a : ℤ) ^ (n.primeFactors.filter (fun p => p ∉ d.P₀)).card * d.coeff n := by
  have hu : d.compensated.coeff n =
      ∏ p ∈ d.S₀ ∪ n.primeFactors, d.compensated.localFactor p (n.factorization p) := by
    unfold LambertDigits.Binary.GeneralLocalData.coeff
    change (∏ p ∈ d.S₀, (a : ℤ) ^ d.inactiveExponent p (n.factorization p) * d.H p (n.factorization p)) *
      (∏ p ∈ n.factorization.support \ d.S₀,
        (a : ℤ) ^ d.inactiveExponent p (n.factorization p) * d.G p (n.factorization p)) = _
    rw [Nat.support_factorization]
    have hH : (∏ p ∈ d.S₀,
        (a : ℤ) ^ d.inactiveExponent p (n.factorization p) * d.H p (n.factorization p)) =
        ∏ p ∈ d.S₀, d.compensated.localFactor p (n.factorization p) :=
      prod_congr rfl (fun p hp => by
        rw [d.compensated_localFactor]
        simp only [localFactor, if_pos hp])
    have hG : (∏ p ∈ n.primeFactors \ d.S₀,
        (a : ℤ) ^ d.inactiveExponent p (n.factorization p) * d.G p (n.factorization p)) =
        ∏ p ∈ n.primeFactors \ d.S₀, d.compensated.localFactor p (n.factorization p) :=
      prod_congr rfl (fun p hp => by
        rw [d.compensated_localFactor]
        simp only [localFactor, if_neg (mem_sdiff.mp hp).2])
    rw [hH, hG, ← prod_union disjoint_sdiff_self_right]
    congr 1
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hu]
  simp_rw [d.compensated_localFactor]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, d.inactiveExponent_sum,
    d.coeff_eq_prod_union]

theorem compensated_typeWeight_mul_active (q n : ℕ) :
    LambertDigits.Binary.typeWeight d.compensated (LambertDigits.Binary.sourceType d.compensated q n) *
      (a : ℚ) ^ (n.primeFactors.filter (fun p => p ∈ d.P₀)).card = (d.coeff n : ℚ) := by
  have h := LambertDigits.Binary.typeWeight_source_mul_pow d.compensated q n
  rw [Nat.support_factorization, d.compensated_coeff, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast] at h
  have hsplit := card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ∈ d.P₀)
  rw [← hsplit, pow_add, ← mul_assoc] at h
  have ha : (a : ℚ) ≠ 0 := by exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
  apply mul_right_cancel₀ (pow_ne_zero _ ha)
  calc
    _ = (a : ℚ) ^ (n.primeFactors.filter (fun p => p ∉ d.P₀)).card * (d.coeff n : ℚ) := h
    _ = _ := mul_comm _ _

#print axioms compensated
#print axioms compensated_typeWeight_mul_active
end PartiallyActiveFactors

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem compensated_typeWeight_identity (q n : ℕ) :
    (LambertDigits.Binary.typeWeight d.factors.compensated
      (LambertDigits.Binary.sourceType d.factors.compensated q n) : ℝ) *
      (c : ℝ) ^ (t * d.activeOmega n) = (d.factors.coeff n : ℝ) := by
  have h := congrArg (fun x : ℚ => (x : ℝ))
    (d.factors.compensated_typeWeight_mul_active q n)
  push_cast at h
  simpa only [activeOmega, ← pow_mul] using h

#print axioms compensated_typeWeight_identity
end PartiallyActiveData
end LambertDigits.NumberFields.Galois
