import LambertDigits.NumberFields.Galois.TruncatedData
import LambertDigits.Binary.Exceptions

/-!
# The actual truncation outside the original exceptional set

The square condition explicitly concerns all large primes. The existing
prefix estimates therefore remain applicable without modification.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cutGood_of_not_badType {P k n : ℕ} (hn : 0 < n)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hgood : ¬ LambertDigits.Binary.badType P k n) :
    d.CutGood P.primesLE k n := by
  intro p hp
  by_cases hP : p ≤ P
  · have hmem : p ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hP, hp⟩
    rw [if_pos (Or.inr hmem)]
    by_contra hlarge
    exact hgood (Or.inr ⟨p, hmem,
      (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩)
  · have hmem : p ∉ P.primesLE := fun h => hP (Nat.le_of_mem_primesLE h)
    have hS' : p ∉ d.factors.S₀ := fun h => hP (hS p h)
    rw [if_neg (by simp only [hS', hmem, or_self, not_false_eq_true])]
    by_contra hlarge
    exact hgood (Or.inl ⟨p, hp, by omega,
      (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩)

theorem cut_coeff_eq_of_not_badType {P k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hgood : ¬ LambertDigits.Binary.badType P k n) :
    (d.cut P.primesLE k hk).factors.coeff n = d.factors.coeff n :=
  d.cut_coeff_eq P.primesLE k hk n (d.cutGood_of_not_badType hn hS hgood)

theorem cut_marks_eq_of_not_badType {P k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hgood : ¬ LambertDigits.Binary.badType P k n) :
    (d.cut P.primesLE k hk).exponent n = d.exponent n ∧
      (d.cut P.primesLE k hk).unitMark n = d.unitMark n :=
  ⟨d.cut_exponent_eq P.primesLE k hk n (d.cutGood_of_not_badType hn hS hgood),
    d.cut_unitMark_eq P.primesLE k hk n (d.cutGood_of_not_badType hn hS hgood)⟩

/-- Uniform in every prefix, with the same paper constant c_(P,k). -/
theorem cut_coeff_disagreement_prefix_mean_le (P k N : ℕ) (hk : 1 ≤ k)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    (((Ioc 0 N).filter (fun n =>
      (d.cut P.primesLE k hk).factors.coeff n ≠ d.factors.coeff n)).card : ℝ) / N ≤
      LambertDigits.Binary.badTypeError P k := by
  apply le_trans _ (LambertDigits.Binary.badType_prefix_mean_le P k N)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast card_le_card (show (Ioc 0 N).filter (fun n =>
      (d.cut P.primesLE k hk).factors.coeff n ≠ d.factors.coeff n) ⊆
      (Ioc 0 N).filter (LambertDigits.Binary.badType P k) from by
    intro n hn
    obtain ⟨hn, hne⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn, ?_⟩
    by_contra hgood
    exact hne (d.cut_coeff_eq_of_not_badType hk (mem_Ioc.mp hn).1 hS hgood))

#print axioms cutGood_of_not_badType
#print axioms cut_coeff_disagreement_prefix_mean_le
end LambertDigits.NumberFields.Galois.PartiallyActiveData
