import LambertDigits.Binary.FiniteWeights
import LambertDigits.Binary.Exceptions
import LambertDigits.Binary.ProxyIdentity

/-! # The retained and original weights agree off the literal bad set

This is the arithmetic agreement statement used. It keeps
exceptional valuation-zero factors and permits zeros and signs in all other
local coefficients. The result concerns the actual rational type weight.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.FiniteEncoding

def fullLocalWeight {a : ℕ} (d : GeneralLocalData a) (p v : ℕ) : ℚ :=
  if p ∈ d.S₀ then (d.H p v : ℚ) / (a : ℚ) ^ (if v = 0 then 0 else 1)
  else if 2 ≤ v then (d.G p v : ℚ) / a else 1

theorem fullLocalWeight_ordinary_support {a n p : ℕ} (d : GeneralLocalData a)
    (hpS : p ∉ d.S₀) (hp : p ∈ n.factorization.support) :
    fullLocalWeight d p (n.factorization p) = (d.G p (n.factorization p) : ℚ) / a := by
  by_cases hv : 2 ≤ n.factorization p
  · simp [fullLocalWeight, hpS, hv]
  · have hnonzero : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hv1 : n.factorization p = 1 := by omega
    have hprime : Nat.Prime p := by
      by_contra hnot
      exact hnonzero (Nat.factorization_eq_zero_of_not_prime n hnot)
    have ha : (a : ℚ) ≠ 0 := by
      exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
    simp [fullLocalWeight, hpS, hv1, d.G_one p hprime hpS, ha]

theorem typeWeight_source_union {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeWeight d (sourceType d q n) =
      ∏ p ∈ d.S₀ ∪ n.factorization.support, fullLocalWeight d p (n.factorization p) := by
  rw [typeWeight_source_product]
  have hu : d.S₀ ∪ (n.factorization.support \ d.S₀) = d.S₀ ∪ n.factorization.support := by
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  rw [← hu, prod_union (disjoint_sdiff_self_right)]
  congr 1
  · apply prod_congr rfl
    intro p hp
    simp only [fullLocalWeight, if_pos hp]
  · apply prod_congr rfl
    intro p hp
    exact (fullLocalWeight_ordinary_support d (mem_sdiff.mp hp).2 (mem_sdiff.mp hp).1).symm

theorem retainedWeight_eq_actual_of_not_bad {a q P k n : ℕ} (d : GeneralLocalData a)
    (hn : 0 < n) (hS : ∀ p ∈ d.S₀, p ≤ P) (hgood : ¬ badType P k n) :
    retainedWeight d P.primesLE k n = typeWeight d (sourceType d q n) := by
  rw [retainedWeight, typeWeight_source_union]
  apply prod_congr_of_eq_on_inter
  · intro p hp hnot
    have hpS : p ∉ d.S₀ := fun h => hnot (mem_union.mpr (Or.inl h))
    have hpval : p ∉ n.factorization.support := fun h => hnot (mem_union.mpr (Or.inr h))
    have hv : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpval
    simp [retainedLocalWeight, hv, hpS]
  · intro p hp hnot
    have hpS : p ∉ d.S₀ := by
      intro hmem
      exact hnot (Nat.mem_primesLE.mpr ⟨hS p hmem, d.S₀_prime p hmem⟩)
    have hpval : p ∈ n.factorization.support := (mem_union.mp hp).resolve_left hpS
    have hprime : Nat.Prime p := by
      by_contra hnp
      exact Finsupp.mem_support_iff.mp hpval (Nat.factorization_eq_zero_of_not_prime n hnp)
    have hpP : P < p := by
      by_contra hle
      exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
    have hv : ¬ 2 ≤ n.factorization p := by
      intro hv2
      exact hgood (Or.inl ⟨p, hprime, hpP,
        (hprime.pow_dvd_iff_le_factorization hn.ne').mpr hv2⟩)
    simp [fullLocalWeight, hpS, hv]
  · intro p hp hp'
    have hprime := Nat.prime_of_mem_primesLE hp
    have hv : n.factorization p ≤ k := by
      by_contra hlarge
      exact hgood (Or.inr ⟨p, hp,
        (hprime.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩)
    simp only [retainedLocalWeight, if_pos hv, fullLocalWeight]

#print axioms typeWeight_source_union
#print axioms retainedWeight_eq_actual_of_not_bad

end LambertDigits.Binary.FiniteEncoding
